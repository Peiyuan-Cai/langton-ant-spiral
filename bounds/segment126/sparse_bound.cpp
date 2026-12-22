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
constexpr int W=768, M=W*W, O=384*W+384;
constexpr int step[4]={W,1,-W,-1};
int x(int p){ return (p%W)-384; }
int y(int p){ return (p/W)-384; }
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
  // All starting coordinates in [-384,383] enter [-2,1] in <=192 steps.
  // On this box the partner has period two.
  for(int i=0;i<195;i++){goal.required[p]|=first[q];q=partner(q);}
 }
 return goal;
}

constexpr int Words=96;
using Mask=array<uint64_t,Words>;
struct Demand {
 Mask used{},dark{};
 void set(int j,int c) {
  auto bit=uint64_t(1)<<(j&63);
  used[j>>6]|=bit;
  if(c)dark[j>>6]|=bit;else dark[j>>6]&=~bit;
 }
};
struct Search {
 Seed s;Goal goal;string out;
 int kx,ky,newMax,a,ceiling,stopAt=-1,startAt=0,lastBlack=0,maxEnd=0;
 uint64_t nodes=0,pairs=0,hits=0,checks=0,feasible=0;
 vector<Head> pose;vector<int> bit,first,last;
 int id[M],nWords=0,paid=0,outside=0,nActive=0;
 Grid current{},initial{},known{};
 Mask seen{},black{};
 vector<Demand> demands;
 vector<vector<int>> at;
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
    ensure(abs(x(h.p))<380&&abs(y(h.p))<380,"future scan left buffer");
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
  // Every mandatory dark cell that has been visited during the
  // replacement ends with a right turn there. Use the bound of
  // Suffix.Growth.turn_bound on each contiguous block of turns.
  const int newRights=(3*newMax+6)/4;
  ensure(least-newRights>=s.n,"unable to exclude late joins");
  // An additional safe cutoff before the chosen lap. This only strengthens
  // the runtime, and is not required for the finite reduction.
  maxEnd=-1;
  for(int j=s.t;j-->0;){
   int p=pose[j].p;
   if(first[p]>=lastBlack){needed+=bit[j]-req[p];req[p]=bit[j];}
   if(needed-newRights<s.n){maxEnd=j;break;}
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

   id[p]=last[p]>=0?nActive++:-1;
  }
  nWords=(nActive+63)/64;ensure(nWords<=Words,"too many visited cells");
  checkFuture();
  demands.resize(maxEnd+1);
  Demand right;
  for(int p=0;p<M;p++)if(goal.required[p]&&id[p]>=0)right.set(id[p],state[p]);
  for(int i=s.t;i-->0;){
   right.set(id[pose[i].p],bit[i]);
   if(i<=maxEnd)demands[i]=right;
  }
  current=s.b;initial=s.b;
  at.resize(nActive*4);
  for(int i=0;i<=maxEnd;i++)at[id[pose[i].p]*4+pose[i].d].push_back(i);
 }
 void report(int b,int newLength,int cost){
  Grid candidate{};
  auto &r=demands[b];
  int count=0;
  for(int p=0;p<M;p++){
   int i=id[p];
   candidate[p]=known[p]?initial[p]:(i>=0&&((r.dark[i>>6]>>(i&63))&1));
   count+=candidate[p];
  }
  ensure(count==cost,"count mismatch");
  int t=s.t+newLength-(b-a);Grid state=candidate;Head h=s.start;
  for(int i=0;i<t;i++){
   ensure(abs(x(h.p))<382&&abs(y(h.p))<382,"candidate left certified area");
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

 inline void test(int b,int used,int startWord){
  pairs++;
  if(outside||paid>ceiling)return;
  const auto &r=demands[b];
  int cost=paid;
  for(int j=startWord,t=0;t<nWords;t++){
   checks++;
   if((black[j]^r.dark[j])&seen[j]&r.used[j])return;
   cost+=popcount(r.dark[j]&~seen[j]);if(cost>ceiling)return;
   if(++j==nWords)j=0;
  }
  feasible++; report(b,used,cost);
 }

 inline void write(int p,int value,bool fresh){
  int j=id[p];
  current[p]=value;
  if(j>=0){
   uint64_t mask=uint64_t(1)<<(j&63);
   if(value)black[j>>6]|=mask;else black[j>>6]&=~mask;
   if(fresh)seen[j>>6]^=mask;
  }
 }
 void branch(Head h,int used,int rem,int additions,bool root=false){
  nodes++;
  if(used>=newMax||paid>ceiling)return;
  const int p=h.p,c=current[p];
  const bool fresh=!known[p];
  if(fresh)known[p]=1;
  if(!root)descend(h,used,rem,additions,c,fresh);
  if(fresh&&rem&&(c||additions)){
   initial[p]=1-c;
   descend(h,used,rem-1,additions-(1-c),1-c,true);
   initial[p]=c;
  }
  if(fresh)known[p]=0;
 }
 inline void descend(Head h,int used,int rem,int additions,int c,bool fresh){
  int p=h.p,old=current[p],next=1-c;
  if(fresh)paid+=c;
  // Cells outside the old footprint start white. A mandatory one
  // must finish white. Count current violations outside the masks.
  int delta=(id[p]<0&&goal.required[p])?(next-old):0;
  outside+=delta;write(p,next,fresh);h.move(c);
  int j=id[p];
  if(h==pose[a])test(a,used+1,id[h.p]>>6);
  // A mixed splice in normal form has opposite final turns at the
  // same last read site. Thus at most one old cut is possible here.
  int b=last[p]+1;
  if(b>a&&b<=maxEnd&&!goal.required[p]&&bit[b-1]!=c&&pose[b]==h)
   test(b,used+1,j>>6);
  branch(h,used+1,rem,additions);
  write(p,old,fresh);outside-=delta;
  if(fresh)paid-=c;
 }
 void run(int edits,int additions){
  initialize();ceiling=s.n-1;
  for(a=0;a<=lastBlack&&a<=maxEnd;a++){
   Head h=pose[a];int p=h.p;
   if(first[p]==a&&a>=startAt&&(stopAt<0||a<stopAt)){
    // Empty replacement. No new turn is required.
    for(int b:at[id[p]*4+h.d])if(b>a)test(b,0,id[p]>>6);
    branch(h,0,edits,additions,true);
   }
   bool fresh=!known[p];if(fresh){known[p]=1;paid+=s.b[p];}
   write(p,1-current[p],fresh);
   if(a&&a%1000==0)stats();
  }
  stats();
 }
 void stats(){
  cerr<<"a="<<a<<" nodes="<<nodes<<" pairs="<<pairs<<" words="<<checks<<" cheap="<<feasible<<" hits="<<hits<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<"\n";
 }
};
} // namespace
int main(int argc,char**argv){
 if(argc<9||argc>11){cerr<<"Usage: sparse_bound reference.txt seed.in kx ky max_new edits additions output_prefix [begin end]\n";return 2;}
 static Search s;s.s=readSeed(argv[2]);s.kx=stoi(argv[3]);s.ky=stoi(argv[4]);s.goal=buildGoal(argv[1],s.kx,s.ky);
 s.newMax=stoi(argv[5]);s.out=argv[8];
 int edits=stoi(argv[6]),adds=stoi(argv[7]);
 if(argc>9)s.startAt=stoi(argv[9]);
 if(argc>10)s.stopAt=stoi(argv[10]);
 ensure(s.newMax>=0&&s.newMax<=580&&edits>=0&&adds>=0,"unsupported limits");
 s.run(edits,adds);
 if(argc>9)cout<<"PARTIAL ";
 cout<<"{\"population\":"<<s.s.n<<",\"delay\":"<<s.s.t<<",\"max_new\":"<<s.newMax<<",\"edits\":"<<edits<<",\"adds\":"<<adds<<",\"nodes\":"<<s.nodes<<",\"hits\":"<<s.hits<<",\"best\":"<<s.ceiling+1<<"}\n";
}
