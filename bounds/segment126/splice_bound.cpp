// Exact local stability test for a finite prefix leading to a rectangular spiral lap.
// See README.md for the quantifiers, normalization, and pruning arguments.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
namespace {
constexpr int W=256, M=W*W, O=128*W+128;
constexpr int step[4]={W,1,-W,-1};
int x(int p){ return (p%W)-128; }
int y(int p){ return (p/W)-128; }
int site(int a,int b){ return O+a+W*b; }
void ensure(bool ok,const char* why){ if(!ok)throw runtime_error(why); }
int partner(int p){ return p+(x(p)<0?2:-2)+W*(y(p)<0?2:-2); }
using Grid=array<uint8_t,M>;
struct Head {
 int p,d;
 void move(int c){d=(d+1+2*c)&3;p+=step[d];}
 void retreat(int c){p-=step[d];d=(d+1+2*c)&3;} // c is the post-visit bit
 bool operator==(const Head&) const=default;
};
struct Seed { Grid b{}; Head start{}; int n=0,t=0; };
Seed readSeed(string path){
 ifstream in(path);Seed s;int a=0,b=0;
 auto valid=[](int v){return v>=-60&&v<=60;};
 in>>s.t>>a>>b>>s.start.d>>s.n;
 ensure(!in.fail()&&s.start.d>=0&&s.start.d<4&&valid(a)&&valid(b),"bad start");
 s.start.p=site(a,b);
 ensure(s.t>0&&s.t<1000000&&s.n>0&&s.n<10000,"bad input size");
 for(int i=0;i<s.n;i++){
  in>>a>>b;ensure(!in.fail()&&valid(a)&&valid(b),"bad site");
  int p=site(a,b);ensure(!s.b[p],"duplicate site");s.b[p]=1;
 }
 string extra;ensure(!(in>>extra),"unexpected fields");return s;
}
struct Goal { Grid color{},required{};Head end{};int radius=999; };
Goal buildGoal(string path,int kx,int ky){
 ensure(min(kx,ky)>=0&&max(kx,ky)<=8,"unsupported rectangle");
 ifstream f(path);string row;Grid board{},first{};int n=0;
 for(int i=0;i<86;i++){
  f>>row;ensure(row.size()==78,"reference width");
  for(int j=0;j<78;j++){
   ensure(row[j]=='X'||row[j]=='.',"reference character");
   if(row[j]=='X'){board[site(j-38,46-i)]=1;n++;}
  }
 }
 ensure(n==741&&!(f>>row),"reference size");
 Head h{site(-8,40),0};Goal goal;
 goal.end=Head{site(-8-2*kx,40+2*ky),0};
 static Grid origin;origin=board;
 for(int j=0;j<2488;j++){
  ensure(abs(x(h.p))<120&&abs(y(h.p))<120,"reference left work area");
  first[h.p]=1;
  int c=board[h.p];board[h.p]^=1;h.move(c);
 }
 ensure(h==Head{site(-10,42),0},"reference lap endpoint");
 for(int p=0;p<M;p++){
  if(first[p])goal.radius=min(goal.radius,max(abs(x(p)),abs(y(p))));
  int a=x(p),b=y(p);
  for(int i=0;i<kx;i++)a+=a<0?2:-2;
  for(int i=0;i<ky;i++)b+=b<0?2:-2;
  int q=site(a,b);
  goal.color[p]=origin[q];
  // All starting coordinates in [-128,127] enter [-2,1] in <=64 steps.
  // On this box the partner has period two.
  for(int i=0;i<67;i++){goal.required[p]|=first[q];q=partner(q);}
 }
 return goal;
}
struct Cell {
 int8_t left=-1,right=-1,initial=0;
 bool conflict() const {return left>=0&&right>=0&&left!=right;}
 int cost() const {return left>=0?initial:right==1;}
 bool savable() const {return left<0&&right==1;}
};
struct Profile {
 Cell u[M];int score=0;
 int links[M]{},clash[M],num=0;
 uint64_t live[W][4]{};
 void change(int p,Cell v){
  auto old=u[p];score+=v.cost()-old.cost();
  if(v.conflict()!=old.conflict()){
   if(v.conflict()){links[p]=num;clash[num++]=p;}
   else {int k=links[p],last=clash[--num];clash[k]=last;links[last]=k;}
  }
  if(old.savable()!=v.savable())live[p/W][(p%W)/64]^=uint64_t(1)<<(p%64);
  u[p]=v;
 }
 void advance(int p,int c){
  auto v=u[p];if(v.left<0)v.initial=c;v.left=c^1;change(p,v);
 }
 void backward(int p,int c){auto v=u[p];v.right=c^1;change(p,v);}
 // Does the rectangle contain at least k currently savable commitments?
 bool enough(int x0,int x1,int y0,int y1,int k) const {
  int a=x0>>6,b=x1>>6;
  uint64_t left=~uint64_t(0)<<(x0&63),right=~uint64_t(0)>>(63-(x1&63));
  if(a==b){
   uint64_t mask=left&right;
   for(int r=y0;r<=y1;r++)if((k-=popcount(live[r][a]&mask))<=0)return true;
  }else{
   for(int r=y0;r<=y1;r++){
    k-=popcount(live[r][a]&left)+popcount(live[r][b]&right);
    for(int j=a+1;j<b;j++)k-=popcount(live[r][j]);
    if(k<=0)return true;
   }
  }
  return false;
 }
};
struct Search {
 Seed s;Goal goal;string out;
 int kx,ky,newMax,a,b,allowed,ceiling,stopAt=-1,startAt=0,lastBlack=0,maxEnd=0;
 uint64_t nodes=0,forced=0,choices=0,insertions=0,erased=0,eligible=0,hits=0,
  massPruned=0,extentPruned=0,posePruned=0;
 vector<Head> pose;vector<int> bit,first,last;
 Profile prof;
 uint64_t pureNodes=0,mixedNodes=0;
 // If b is on or beyond the certified tail, its head must lie on a
 // reference footprint. The partner relation forces those footprints
 // outwards. For every geometrically reachable lap, count dark first
 // reads outside all possible fixed prefixes, scanning one extra lap.
 void checkFuture(){
  for(int p=0;p<M;p++)if(s.b[p]){
   ensure(first[p]<s.t,"baseline does not read every initial mark");
   lastBlack=max(lastBlack,first[p]);
  }
  int startRadius=0;
  for(int t=0;t<=lastBlack;t++)startRadius=max(startRadius,max(abs(x(pose[t].p)),abs(y(pose[t].p))));
  ensure(goal.radius>2,"reference inner radius too small");
  int reach=startRadius+(newMax+1)/2;
  int finalLap=(reach-goal.radius)/2;
  int count=0,least=1000000;
  vector<int> loc;vector<int8_t> bits;
  Grid board=goal.color;Head h=goal.end;
  for(int i=0;i<=finalLap+1;i++){
   ensure(h==Head{site(-8-2*(kx+i),40+2*(ky+i)),0},"bad future reference lap");
   for(int j=0;j<2488+64*(kx+ky)+128*i;j++){
    ensure(abs(x(h.p))<126&&abs(y(h.p))<126,"future scan left buffer");
    int c=board[h.p];loc.push_back(h.p);bits.push_back(c);
    if(i<=finalLap)count++;
    board[h.p]^=1;h.move(c);
   }
  }
  Grid req{};int needed=0;
  for(int j=int(loc.size());j-->0;){
   int p=loc[j];
   if(first[p]>=lastBlack){needed+=bits[j]-req[p];req[p]=bits[j];}
   if(j<count)least=min(least,needed);
  }
  ensure(least-newMax>=s.n,"unable to exclude late joins");
  // An additional safe cutoff before the chosen lap. This only strengthens
  // the runtime, and is not required for the finite reduction.
  maxEnd=-1;
  for(int j=s.t;j-->0;){
   int p=pose[j].p;
   if(first[p]>=lastBlack){needed+=bit[j]-req[p];req[p]=bit[j];}
   if(needed-newMax<s.n){maxEnd=j;break;}
  }
  cerr<<"last_black="<<lastBlack<<" start_radius="<<startRadius<<" footprint_min="<<goal.radius
      <<" max_lap="<<finalLap<<" min_dark="<<least<<" last_cut="<<maxEnd<<"\n";
 }

 void initialize(){
  pose.resize(s.t+1);bit.resize(s.t);first.assign(M,s.t);last.assign(M,-1);
  Grid state=s.b;Head h=s.start;
  for(int t=0;t<s.t;t++){
   ensure(abs(x(h.p))<=62&&abs(y(h.p))<=62,"baseline outside certified range");
   pose[t]=h;bit[t]=state[h.p];state[h.p]^=1;
   first[h.p]=min(first[h.p],t);last[h.p]=t;h.move(bit[t]);
  }
  pose[s.t]=h;ensure(h==goal.end,"wrong baseline endpoint");
  for(int p=0;p<M;p++){
   ensure(!goal.required[p]||goal.color[p]==state[p],"wrong baseline future colours");
   if(last[p]>=0||goal.required[p])prof.change(p,{-1,(int8_t)s.b[p],0});
  }
  ensure(prof.score==s.n,"remove unused nonmandatory initial black cells first");
 }
 void report(int newLength){
  Grid candidate{};int count=0;
  for(int p=0;p<M;p++)count+=candidate[p]=prof.u[p].cost();
  ensure(count==prof.score,"count mismatch");
  int t=s.t+newLength-(b-a);Grid state=candidate;Head h=s.start;
  for(int i=0;i<t;i++){
   ensure(abs(x(h.p))<127&&abs(y(h.p))<127,"candidate left certified area");
   if(i<a)ensure(h==pose[i]&&bit[i]==state[h.p],"prefix mismatch");
   if(i>=a+newLength){int j=i-(a+newLength)+b;ensure(h==pose[j]&&bit[j]==state[h.p],"suffix mismatch");}
   int c=state[h.p];state[h.p]^=1;h.move(c);
  }
  ensure(h==goal.end,"wrong candidate endpoint");
  for(int p=0;p<M;p++)ensure(!goal.required[p]||goal.color[p]==state[p],"wrong candidate future colours");
  string name=out+to_string(count)+"_"+to_string(a)+"_"+to_string(b)+".json";
  ofstream f(name);f<<"{\"black\":[";bool comma=false;
  for(int p=0;p<M;p++)if(candidate[p]){
   if(comma)f<<",";
   f<<"["<<x(p)<<","<<y(p)<<"]";comma=true;
  }
  f<<"],\"pos\":["<<x(s.start.p)<<","<<y(s.start.p)<<"],\"heading\":"<<s.start.d<<",\"steps\":"<<t<<",\"x\":"<<kx<<",\"y\":"<<ky<<"}\n";
  ensure(f.good(),"write failure");f.close();hits++;ceiling=count-1;
  cout<<"Improvement: "<<name<<" length "<<(b-a)<<" -> "<<newLength<<", delay "<<t<<"\n"<<flush;
 }
 // All unprocessed visits lie in this box. It includes the current left
 // pose and the cell immediately preceding the right pose.
 inline bool possible(Head l,Head r,int budget){
  if(prof.num+max(0,prof.score-ceiling)>budget)return false;
  int q=r.p-step[r.d];int horiz=(budget-1+int(!(l.d&1)))/2,vert=budget-1-horiz;
  int ax=l.p%W,bx=q%W,ay=l.p/W,by=q/W;
  if(abs(ax-bx)>horiz||abs(ay-by)>vert){posePruned++;return false;}
  int x0=(ax+bx-horiz)/2,x1=(ax+bx+horiz)/2;
  int y0=(ay+by-vert)/2,y1=(ay+by+vert)/2;
  for(int j=0;j<prof.num;j++){
   int p=prof.clash[j];
   if(p%W<x0||p%W>x1||p/W<y0||p/W>y1){extentPruned++;return false;}
  }
  if(prof.score>ceiling&&!prof.enough(x0,x1,y0,y1,prof.score-ceiling)){
   massPruned++;return false;
  }
  return true;
 }
 inline int leftNeighbors(Head l)const{
  int a=step[(l.d+1)&3];
  return int(prof.u[l.p+a].left>=0)+int(prof.u[l.p-a].left>=0);
 }
 inline int rightNeighbors(Head r)const{
  int q=r.p-step[r.d],a=step[(r.d+1)&3];
  return int(prof.u[q+a].right>=0)+int(prof.u[q-a].right>=0);
 }
 void solve(Head l,Head r,int budget){
  nodes++;
  if(l==r&&prof.num==0&&prof.score<=ceiling)report(allowed-budget);
  if(budget<=0||!possible(l,r,budget))return;
  int p=l.p,q=r.p-step[r.d];Cell u=prof.u[p],v=prof.u[q];
  bool forward=u.left>=0||(v.right<0&&leftNeighbors(l)>rightNeighbors(r));
  if(forward){
   int low=u.left<0?0:u.left,high=u.left<0?1:u.left;
   if(high==low)forced++;else choices++;
   for(int c=low;c<=high;c++){
    Head next=l;next.move(c);prof.advance(p,c);
    solve(next,r,budget-1);prof.change(p,u);
   }
  }else{
   int low=v.right<0?0:v.right, high=v.right<0?1:v.right;
   if(high==low)forced++;else choices++;
   for(int c=low;c<=high;c++){
    Head next=r;next.retreat(c);prof.backward(q,c);
    solve(l,next,budget-1);prof.change(q,v);
   }
  }
 }
 void pair(){
  int old=b-a;
  // Every path between two fixed poses has the same length modulo four.
  allowed=newMax-((newMax-(old&3)+4)&3);
  if(allowed<0)return;
  if(old>0&&pose[a]==pose[b]&&!prof.num){
   erased++;
   if(prof.score<=ceiling)report(0);
  }
  if(allowed==0)return;
  if(old>0){int q=pose[b-1].p;if(last[q]!=b-1||goal.required[q])return;}
  Head l=pose[a],r=pose[b];int p=l.p;Cell before=prof.u[p];
  prof.advance(p,1-bit[a]);l.move(1-bit[a]);
  uint64_t oldNodes=nodes;
  if(!old){
   insertions++;solve(l,r,allowed-1);pureNodes+=nodes-oldNodes;
  }else{
   eligible++;
   if(l==r&&!prof.num&&prof.score<=ceiling)report(1);
   if(allowed>=2){
    int q=pose[b-1].p;Cell after=prof.u[q];
    prof.backward(q,bit[b-1]);r.retreat(bit[b-1]);
    solve(l,r,allowed-2);prof.change(q,after);
   }
   mixedNodes+=nodes-oldNodes;
  }
  prof.change(p,before);
 }
 void run(){
  initialize();checkFuture();ceiling=s.n-1;
  for(a=0;a<=lastBlack&&a<=maxEnd;a++){
   if(first[pose[a].p]==a&&a>=startAt&&(stopAt<0||a<stopAt)){
    int lastB=a;
    for(b=a;b<=maxEnd;b++){
     if(b>a){
      int q=pose[b-1].p;Cell c=prof.u[q];
      c.right=(last[q]<b&&!goal.required[q])?-1:1-bit[b-1];
      prof.change(q,c);
     }
     lastB=b;
     if(prof.num+max(0,prof.score-ceiling)<=newMax)pair();
    }
    for(int i=lastB;i-->a;){int q=pose[i].p;Cell c=prof.u[q];c.right=bit[i];prof.change(q,c);}
   }
   if(a<s.t){
    int p=pose[a].p;prof.advance(p,bit[a]);Cell c=prof.u[p];
    c.right=(last[p]<=a&&!goal.required[p])?-1:1-bit[a];prof.change(p,c);
   }
   ensure(prof.num==0&&prof.score==s.n,"broken base profile");
   if(a&&a%1000==0)stats();
  }
  stats();
 }
 void stats(){
  cerr<<"a="<<a<<" insertion="<<insertions<<" deletion="<<erased<<" pairs="<<eligible<<" nodes="<<nodes<<" pure="<<pureNodes<<" mixed="<<mixedNodes<<" fixed="<<forced<<" split="<<choices<<" geom="<<extentPruned<<" mass="<<massPruned<<" hits="<<hits<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<"\n";
 }
};
} // namespace
int main(int argc,char**argv){
 if(argc<7||argc>9){cerr<<"Usage: splice_bound reference.txt seed.in kx ky max_new output_prefix [begin end]\n";return 2;}
 static Search s;s.s=readSeed(argv[2]);s.kx=stoi(argv[3]);s.ky=stoi(argv[4]);s.goal=buildGoal(argv[1],s.kx,s.ky);
 s.newMax=stoi(argv[5]);s.out=argv[6];
 if(argc>7)s.startAt=stoi(argv[7]);
 if(argc>8)s.stopAt=stoi(argv[8]);
 ensure(s.newMax>=0&&s.newMax<=100,"unsupported limits");
 s.run();
 if(argc>7)cout<<"PARTIAL ";
 cout<<"{\"population\":"<<s.s.n<<",\"delay\":"<<s.s.t<<",\"max_new\":"<<s.newMax<<",\"nodes\":"<<s.nodes<<",\"hits\":"<<s.hits<<",\"best\":"<<s.ceiling+1<<"}\n";
}
