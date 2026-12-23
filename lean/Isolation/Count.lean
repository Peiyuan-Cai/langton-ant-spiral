import Isolation.Change

/-! Pass from the local test to cardinalities of finite sets in the plane. -/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 1500000

def Data.born (d : Data) := (d.zone.filter d.mayGain).toFinset
def Data.gone (d : Data) := (d.zone.filter d.mustLose).toFinset

def Data.bound (d : Data) : Int :=
  (d.born.card : Int) - (d.gone.card : Int)

theorem Data.fits.upper {d : Data} {s : State} {A B : Finset Cell}
    (h : d.fits (view s A) (view s B)) :
    ((islands B).card : Int) - (islands A).card ≤ d.bound := by
  let U := d.born.image (world s)
  let V := d.gone.image (world s)
  have born : islands B \ islands A ⊆ U := by
    intro p hp
    obtain ⟨z,rfl⟩ := onto s p
    rw [Finset.mem_sdiff,island_iff,island_iff] at hp
    exact Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr (List.mem_filter.mpr
      (h.gain hp.2 hp.1)),rfl⟩
  have gone : V ⊆ islands A \ islands B := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_sdiff,island_iff,island_iff]
    exact h.loss (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
  have hu := (Finset.card_le_card born).trans
    (Finset.card_image_le (s:=d.born) (f:=world s))
  have hv := Finset.card_le_card gone
  have eq : V.card = d.gone.card := Finset.card_image_of_injective _ (inj s)
  have ea := Finset.card_sdiff_add_card_inter (islands A) (islands B)
  have eb := Finset.card_sdiff_add_card_inter (islands B) (islands A)
  rw [Finset.inter_comm (islands B)] at eb
  unfold Data.bound
  omega

#print axioms Data.fits.upper
end Isolation
