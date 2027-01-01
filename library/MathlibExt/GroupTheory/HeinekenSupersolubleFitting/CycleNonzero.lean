/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.OrbitVector
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakAmbient

/-!
# The five-cycle test in an arbitrary central extension, without discarding power errors
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key (innerCenter)
open Key (Commuting commuting_iff)
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- The embedding obtained by translating the given copy of `P` by the `i`th power of the
operator. -/
abbrev copyAt (a : MulAut G) (l : P →* G) (i : Fin 5) := (a ^ i.val).toMonoidHom.comp l

/-- If an operator of order dividing five translates an embedded copy of `P` into five copies
inside `D` with distinct slots commuting modulo a subgroup centralizing `D`, the weighted words
and edge differences in the conclusion have nontrivial fourfold commutator. -/
theorem five_cycle_nonzero {D Z : Subgroup G} [Z.Normal] (hz : Z ≤ centralizer D) (a :
    MulAut G) (h5 : a ^ 5 = 1)
    (l : P →* G) (hi : Function.Injective l) (hD : ∀ i, (copyAt a l i).range ≤ D)
    (hcross : ∀ i j, i ≠ j → ⁅(copyAt a l i).range, (copyAt a l j).range⁆ ≤ Z) :
    let u := word a (shiftSeed a (l b))
    let v := word a (shiftSeed a (l c))
    let z := shiftSeed a (l c)
    let w := shiftSeed a ((a ^ 4) (l c))
    ⁅⁅⁅u, v⁆, z⁆, w⁆ ≠ 1 := by
  let q := QuotientGroup.mk' Z
  let t := copyAt a l
  let f (i : Fin 5) := q.comp (t i)
  have comm : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y) := by
    intro i j hij x y
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅q (t i x), q (t j y)⁆ = 1; rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hcross _ _ hij (commutator_mem_commutator ⟨x,
      rfl⟩ ⟨y, rfl⟩))
  let F := MonoidHom.noncommPiCoprod f comm
  have single (i : Fin 5) (x : P) : F (Pi.mulSingle i x) = q (t i x) :=
    MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have ha (i : Fin 5) : a ^ (i + 1).val = a ^ i.val * a := by
    by_cases h : i.val = 4
    · have hi : i = 4 := Fin.ext h; subst i; change a ^ 0 = a ^ 4 * a; rw [← pow_succ, h5, pow_zero]
    · have hv : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add]; apply Nat.mod_eq_of_lt; change i.val + 1<5; omega
      rw [hv, pow_succ]
  have ed (i : Fin 5) (x : P) : F (edge i x) = q ((a ^ i.val) (shiftSeed a (l x))) := by
    rw [edge, map_mul, map_inv, single, single]
    change q ((a ^ (i + 1).val) (l x)) * (q ((a ^ i.val) (l x)))⁻¹ = _
    rw [ha, shiftSeed, map_mul, map_inv, map_mul, map_inv]; rfl
  have vec (x : P) : F (vector x) = q (word a (shiftSeed a (l x))) := by
    simp only [vector, five, word, map_mul, map_pow, ed]; rfl
  let z := shiftSeed a (l c)
  let w := shiftSeed a ((a ^ 4) (l c))
  let u := word a (shiftSeed a (l b))
  let v := word a z
  have htr : q ⁅⁅u, v⁆, z⁆ = q (t 0 t₀ * t 1 t₁) := by
    rw [map_commutatorElement, map_commutatorElement, ← vec b, ← vec c,
      show q z = F (edge 0 c) from (ed 0 c).symm, ← map_commutatorElement, ← map_commutatorElement,
      triple_vector, map_mul, single, single, map_mul]
  have mixed (i j : Fin 5) (hij : i ≠ j) {x : P} (hx : x ∈ _root_.commutator P) (y : P) :
      Commute (t i x) (t j y) := by
    have hrot : ⁅⁅(t i).range, (t j).range⁆, (t i).range⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr
      (((hcross _ _ hij).trans hz).trans (Set.centralizer_subset (hD i)))
    have h₃ : ⁅⁅(t i).range, (t i).range⁆, (t j).range⁆ = ⊥ :=
      commutator_commutator_eq_bot_of_rotate hrot (by rwa [commutator_comm (t j).range (t i).range])
    exact commuting_iff.mpr h₃ _ ((map_commutator_eq _).le (mem_map_of_mem _ hx)) _ ⟨y, rfl⟩
  have hw : w = t 0 c * (t 4 c)⁻¹ := by
    change a ((a ^ 4) (l c)) * _ = l c * _
    rw [show a ((a ^ 4) (l c)) = (a ^ 5) (l c) from rfl, h5]; rfl
  have hwD : w ∈ D := hw.symm ▸ D.mul_mem (hD 0 ⟨_, rfl⟩) (D.inv_mem (hD 4 ⟨_, rfl⟩))
  change ⁅⁅⁅u, v⁆, z⁆, w⁆ ≠ 1
  intro he
  have ht := commutatorElement_eq_one_iff_commute.mp he
  change Commute ⁅⁅u, v⁆, z⁆ w at ht
  have hk : (⁅⁅u, v⁆, z⁆)⁻¹ * (t 0 t₀ * t 1 t₁) ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
    change q (_ * _) = 1; rw [map_mul, map_inv, htr, inv_mul_cancel])
  have hm : Commute (t 0 t₀ * t 1 t₁) w := by
    have hcomm : Commute _ w := (mem_centralizer_iff.mp (hz hk) w hwD).symm
    simpa only [mul_inv_cancel_left] using ht.mul_left hcomm
  have h1 : Commute (t 1 t₁) w := hw.symm ▸ (mixed 1 0 (by decide) t₁_derived c).mul_right
    (mixed 1 4 (by decide) t₁_derived c).inv_right
  have h0 : Commute (t 0 t₀) w := by simpa only [mul_inv_cancel_right] using hm.mul_left h1.inv_left
  rw [hw] at h0
  have hn : Commute (t 0 t₀) (t 0 c) := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h0.mul_right (mixed 0 4
      (by decide) t₀_derived c)
  change Commute (l t₀) (l c) at hn
  exact t₀_noncommute (hi ((map_mul l _ _).trans (hn.eq.trans (map_mul l _ _).symm)) : Commute t₀ c)

end HeinekenWitness.Orbit
