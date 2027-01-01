/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshDrawing
public import Mathlib.Data.Nat.Pairing

/-!
# Distinct natural numbers for mesh labels

Reserve seventeen consecutive addresses per paired coordinate,
one for the primary vertex and eight for each outgoing direction.
Addresses for missing links or unused private sites may stay isolated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- The first address for the given coordinate pair. -/
def firstAddr (p : ℕ × ℕ) := 17 * Nat.pair p.1 p.2

/-- Offset the east or north block of a link by `j`, using `j < 8` for a private
position. -/
def postAddr (e : Link) (j : ℕ) :=
  firstAddr e.1 + (if e.2 then 9 else 1) + j

/-- Assign an address to every primary or private label. -/
def addr : Label → ℕ
  | .inl p => firstAddr p
  | .inr (e,i) => postAddr e i.val

/-- Distinct labels have distinct addresses by `Nat.pair_eq_pair`
and disjoint ranges for the two eight-element sets of positions. -/
theorem addr_injective : Function.Injective addr := by
  rintro (p | ⟨⟨p,b⟩,i⟩) (q | ⟨⟨q,d⟩,j⟩) he
  · simpa [addr,firstAddr,Nat.pair_eq_pair,Prod.ext_iff] using he
  · cases d <;> simp [addr,firstAddr,postAddr] at he <;> omega
  · cases b <;> simp [addr,firstAddr,postAddr] at he <;> omega
  · have hp : Nat.pair p.1 p.2 = Nat.pair q.1 q.2 := by
      cases b <;> cases d <;> simp [addr,postAddr,firstAddr] at he <;> omega
    have eq := Prod.ext_iff.mpr (Nat.pair_eq_pair.mp hp)
    subst q
    cases b <;> cases d <;> simp [addr,postAddr,Fin.ext_iff] at he ⊢ <;> omega

namespace Mesh

/-- An exclusive address bound obtained from the coordinates just
past the mesh. -/
def capacity (m : Mesh) := firstAddr (m.w + 1, m.h + 1)

variable {m : Mesh} {e : Link} {k : ℕ}

private theorem room {p : ℕ × ℕ} (hp : p ∈ m.points) : firstAddr p + 16 < m.capacity := by
  have h := Finset.mem_product.mp hp
  have hl := Nat.pair_lt_pair_left p.2 (Finset.mem_range.mp h.1)
  have hu := Nat.pair_lt_pair_right (m.w + 1) (Finset.mem_range.mp h.2)
  simp only [capacity,firstAddr]
  omega

/-- Every label on a link in the mesh has an address below its capacity. -/
theorem address_bound (he : e ∈ m.links) {z : Label} (hz : OnLink e k z) :
    addr z < m.capacity := by
  have hl := room (ends he).1
  have hu := room (ends he).2
  rcases z with p | ⟨d,i⟩
  · rcases hz with rfl | rfl <;> simp only [addr] <;> omega
  · obtain ⟨rfl,_⟩ := hz
    simp only [addr,postAddr]
    split <;> omega

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
