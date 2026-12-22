import RectXYPeriod.Reduce

/-!
For every signed rectangle u=x+8, v=y+8 and every later lap i,
each prescribed site's read history is exactly the corresponding
read history at its projected site in the family starting from
(min u 2, min v 2). This theorem concerns prescribed walks. It does
not assume the existence of a realizing board.
-/

#check RectXY.Period.as_grammar
#check RectXY.Period.initial
#check RectXY.Period.next
#check RectXY.Period.reduce
#check RectXY.Period.after_one
#check RectXY.Period.onto
