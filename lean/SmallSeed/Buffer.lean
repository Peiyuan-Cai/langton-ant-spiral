import Corner.Main

/-!
Window for checking finite data only. Adapted from Benjamin Gundersen's
Corner.Bits and Corner.Observed (MIT), changing the radius from 50 to 64.
The loaded reference theorem and its original evaluator remain unchanged.
The bit identities below hold on the entire infinite lattice.
-/
namespace SmallSeed.Buffer
open Ant Corner

def inside (q : Cell) : Bool := decide (q.1.natAbs ≤ 64 ∧ q.2.natAbs ≤ 64)
def idx (q : Cell) : Nat := (q.2+64).toNat * 129 + (q.1+64).toNat
def bit (m : Nat) : Board := fun q => inside q && m.testBit (idx q)
def put (m : Nat) (q : Cell) := m ||| 2 ^ idx q
def toggle (m : Nat) (q : Cell) := m ^^^ 2 ^ idx q

private theorem distinct {q z : Cell} (h : inside q = true) (g : inside z = true) :
    idx q = idx z ↔ q = z := by
  simp only [inside,decide_eq_true_eq] at h g
  simp only [idx,Prod.ext_iff]
  omega

/-- Inserting a black square is ordinary union with its singleton. -/
theorem put_bit (m : Nat) {q : Cell} (h : inside q = true) (z : Cell) :
    bit (put m q) z = true ↔ z = q ∨ bit m z = true := by
  cases g : inside z with
  | false =>
    have nz : z ≠ q := fun e => by subst z; rw [h] at g; contradiction
    simp [bit,g,nz]
  | true =>
    simp only [bit,put,g,Bool.true_and,Nat.testBit_or,Nat.testBit_two_pow,distinct h g,
      Bool.or_eq_true,decide_eq_true_eq]
    rw [or_comm,eq_comm (a:=q)]

/-- A numerical toggle complements the color only at the indicated site. -/
theorem toggle_bit (m : Nat) {q : Cell} (h : inside q = true) :
    bit (toggle m q) = Corner.flip (bit m) q := by
  funext z
  cases g : inside z with
  | false =>
    have nz : q ≠ z := fun e => by subst z; rw [h] at g; contradiction
    simp [bit,g,nz,Corner.flip]
  | true =>
    simp only [bit,toggle,Corner.flip,g,Bool.true_and,Nat.testBit_xor,Nat.testBit_two_pow,
      distinct h g]
    by_cases e : q = z <;> simp [e]

/-- Bitwise union represents set union at every lattice site. -/
theorem bit_union (m n : Nat) (q : Cell) :
    bit (m ||| n) q = true ↔ bit m q = true ∨ bit n q = true := by
  cases g : inside q <;> simp [bit,g]

def pack : List Cell → Nat × Nat
  | [] => (0,0)
  | q :: qs =>
    let m := pack qs
    (put m.1 q, if bit m.1 q then m.2 else m.2 + 1)

/-- The mask records exactly the listed sites. Its accompanying counter
counts distinct sites even when many different paths reach the same point. -/
theorem pack_spec (qs : List Cell) (ok : qs.all inside = true) :
    (∀ z, bit (pack qs).1 z = true ↔ z ∈ qs) ∧ (pack qs).2 = qs.toFinset.card := by
  induction qs with
  | nil => simp [pack,bit]
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨mem,num⟩ := ih ok.2
    constructor
    · intro z
      simp only [pack,put_bit _ ok.1,mem,List.mem_cons]
    · simp only [pack,List.toFinset_cons,mem,num]
      by_cases h : q ∈ qs
      · rw [if_pos h,Finset.card_insert_of_mem (List.mem_toFinset.mpr h)]
      · rw [if_neg h,Finset.card_insert_of_not_mem (by simpa only [List.mem_toFinset])]

def decodeIndex (i : Nat) : Cell := ((i%129 : Nat) - (64 : Int), (i/129 : Nat) - (64 : Int))
def sites (n : Nat) : List Cell := ((List.range 16641).filter n.testBit).map decodeIndex

private theorem back {i : Nat} (hi : i < 16641) :
    inside (decodeIndex i) = true ∧ idx (decodeIndex i) = i := by
  simp only [inside,decodeIndex,idx,decide_eq_true_eq]
  omega

private theorem forth {z : Cell} (hz : inside z = true) :
    idx z < 16641 ∧ decodeIndex (idx z) = z := by
  simp only [inside,decodeIndex,idx,decide_eq_true_eq,Prod.ext_iff] at *
  omega

/-- Enumerating the set bits recovers exactly the represented black squares. -/
theorem sites_spec (m : Nat) (z : Cell) : z ∈ sites m ↔ bit m z = true := by
  simp only [sites,List.mem_map,List.mem_filter,List.mem_range,bit,Bool.and_eq_true]
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨(back hi).1, by rwa [(back hi).2]⟩
  · rintro ⟨hz,h⟩
    exact ⟨idx z,⟨(forth hz).1,h⟩,(forth hz).2⟩

/-- Different bits in this range represent different sites. -/
theorem sites_distinct (m : Nat) : (sites m).Nodup := by
  unfold sites
  apply List.Nodup.map_on _ (List.nodup_range.filter _)
  intro i hi j hj e
  have a := (back (List.mem_range.mp (List.mem_filter.mp hi).1)).2
  have b := (back (List.mem_range.mp (List.mem_filter.mp hj).1)).2
  exact a.symm.trans ((congrArg idx e).trans b)


/-- Numerical copy of the actual grid in this buffer. -/
def referenceMask : Nat := 0x330000000000000000000000000000003e4c00000000000000003000000000002c493000000000000000300000000000351124000000000000002d00000000002acc470000000000000012c00000000033113e8000000000000005533333333029cc000000000000000000b7fffffffeb2911f8000000000000002d8cccccccca8cc3e80000000000000020c000000003251008000000000000001020000000038ac008000000000000000010000000002010040000000000000000000000000009c007000000000000000200000000000290038000000000000002000000000000c0008000000000000001000000000000100040000000000000000000000000000000700000000000000000000000000000003800000000000000200000000000000008000000000000002800000000000000040000000000000010000000000000000700000000000000048000000000000003800000000000000080000000000000008000000000000002c8000000000000004000000000000002880000000000000070000000000000010c800000000000003800000000000000488000000000000008000000000000002cc80000000000000400000000000000388800000000000007000000000000001fcc80000000000003800000000000000478800000000000008000000000000001c7480000000000004000000000000000443800000000000070000000000000001c4400000000000038000000000000000444000000000000080000000000000001c4000000000000040000000000000000440000000000000700000000000000001c00000000000003800000000000000006000000000000008000000000000000030000000000000040000000000000000380000000000000700000000000000001c00000000000003800000000000000004000000000000008000000000000000020000000000000040000000000000000380000000000000700000000000000001c00000000000003800000000000000004000000000000008000000000000000020000000000000040000000000000000380000000000000700000000000000001c00000000000003800000000000000004000000000000008000000000000000020000000000000040000000000000000380000000000000700000000000000001c000000000000038000000000000000040000000000000180000000000000000200000000000000c0000000000000000380000000000000700000000000000001c00000000000004400000000000000004000000000000047000000000000000020000000000000444000000000000000380000000000004470000000000000001c0000000000003844000000000000000400000000000025c70000000000000002000000000000023c40000000000000038000000000000267f000000000000001c00000000000002238000000000000004000000000000026680000000000000020000000000000022400000000000000380000000000000261000000000000001c00000000000000228000000000000004001000000000002680000000000000020006000000000002000000000000000380128000000000124000000000000001c0072000000000081000000000000000401008000000000628000000000000002006a3e6666666636800000000000000201149fffffffffda0000000000000002f8662999999999954000000000000003f112980000000006900000000000000000672800000000016800000000000002f9119800000000001800000000000001c466a80000000000180000000000000049115800000000000000000000000000192468000000000000000000000000000064f8000000000000000000000000000001980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem in_buffer : grid.all inside = true := by
  apply List.all_eq_true.mpr
  intro q h
  obtain ⟨i,hi,j,hj,_,rfl⟩ := (grid_spec q).mp h
  simp only [inside,decide_eq_true_eq,square]
  omega

set_option Elab.async false
set_option maxRecDepth 48000 in
set_option maxHeartbeats 100000000 in
theorem reference_code : (pack grid).1 = referenceMask := by
  rw [enumerate_eq]
  decide +kernel

theorem reference_color : colors (run seed 0) = bit referenceMask := by
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [← reference_code,(pack_spec _ in_buffer).1]
  simp only [run,colors,decide_eq_true_eq,seed_iff]

end SmallSeed.Buffer
