/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Power
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.PrimeCenter

/-!
# Elementary abelian subgroups of exponent eleven
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped Pointwise commutatorElement

variable {G : Type*} [Group G]

/-- Every element of the first subgroup commutes with every element of the second. -/
def Commuting (S U : Subgroup G) := ∀ x ∈ S, ∀ y ∈ U, Commute x y
/-- An abelian subgroup of exponent dividing eleven. -/
def Elementary (S : Subgroup G) := Commuting S S ∧ ∀ x ∈ S, x ^ 11 = 1

/-- Two subgroups commute elementwise exactly when their commutator subgroup is trivial. -/
theorem commuting_iff {S U : Subgroup G} : Commuting S U ↔ ⁅S, U⁆ = ⊥ := by
  simp only [Commuting, ← le_bot_iff, commutator_le, mem_bot, commutatorElement_eq_one_iff_commute]

/-- In the join of two elementwise commuting subgroups, every element is a product from the two
subgroups. -/
theorem decompose_join {S U : Subgroup G} (hc : Commuting S U) {x : G} (hx : x ∈ S ⊔ U) :
    ∃ a ∈ S, ∃ b ∈ U, a * b = x := by
  have hn := (commutator_eq_bot_iff_le_centralizer.mp (commuting_iff.mp hc)).trans
    (centralizer_le_normalizer (U : Set G))
  change x ∈ (↑S : Set G) * ↑U
  rwa [← coe_mul_of_left_le_normalizer_right S U hn]

/-- The join of commuting elementary abelian eleven-subgroups is elementary abelian. -/
theorem elementary_join {S U : Subgroup G} (s : Elementary S) (u : Elementary U) (hc :
    Commuting S U) :
    Elementary (S ⊔ U) := by
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hc hx
    obtain ⟨c, hc', d, hd, rfl⟩ := decompose_join hc hy
    exact ((s.1 a ha c hc').mul_right (hc a ha d hd)).mul_left
      (((hc c hc' b hb).symm).mul_right (u.1 b hb d hd))
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hc hx
    rw [(hc a ha b hb).mul_pow, s.2 a ha, u.2 b hb, one_mul]

/-- Elementary abelian structure of exponent dividing eleven passes to subgroups. -/
theorem elementary_le {S U : Subgroup G} (h : Elementary U) (hs : S ≤ U) : Elementary S :=
  ⟨fun a ha b hb => h.1 a (hs ha) b (hs hb), fun a ha => h.2 a (hs ha)⟩

/-- The image of an elementary abelian eleven-subgroup is elementary abelian. -/
theorem elem_map {L : Type*} [Group L] {S : Subgroup G} (h : Elementary S) (f : G →* L) :
    Elementary (S.map f) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact (h.1 a ha b hb).map f
  · rintro _ ⟨a, ha, rfl⟩; rw [← map_pow, h.2 a ha, map_one]

private theorem ab_zero {x : P} (h : x ∈ R P) : x.b = 0 ∧ red x.t = 0 := by
  change x ∈ _root_.commutator P at h
  rw [← ab_kernel] at h
  exact Prod.mk.inj (congrArg Multiplicative.toAdd (show abCoords x = 1 from h))

/-- The derived subgroup of the coordinate group is elementary abelian of exponent dividing
eleven. -/
theorem concrete_derived_elementary : Elementary (R P) := by
  constructor
  · intro x hx y hy
    change product x y = product y x
    ext <;> simp [product, bump, (ab_zero hx).2, (ab_zero hy).2, add_comm]
  · intro x hx
    rw [eleventh_power, (ab_zero hx).2]; rfl

/-- Every eleventh power in `P` lies in its derived subgroup. -/
theorem concrete_power_derived (x : P) : x ^ 11 ∈ R P := by
  change _ ∈ _root_.commutator P
  rw [eleventh_power, ← ab_kernel]
  change (Multiplicative.ofAdd (0, red (central (red x.t))) : Multiplicative (F × F)) = 1
  rw [red_central]; rfl

/-- In an embedded copy of `P`, the derived subgroup is elementary abelian and contains the
eleventh powers. -/
theorem copy_derived {W : Subgroup G} (hW : Nonempty (W ≃* P)) :
    Elementary ⁅W, W⁆ ∧ ∀ w ∈ W, w ^ 11 ∈ ⁅W, W⁆ := by
  let e := hW.some.symm
  let f := W.subtype.comp e.toMonoidHom
  have hr : f.range = W := by
    rw [MonoidHom.range_comp, show e.toMonoidHom.range =
      ⊤ from MonoidHom.range_eq_top.mpr e.surjective,
      Subgroup.map_top, range_subtype]
  have hm : (R P).map f = ⁅W, W⁆ := (map_commutator_eq f).trans (by rw [hr])
  refine ⟨hm ▸ elem_map concrete_derived_elementary f, ?_⟩
  intro w hw
  obtain ⟨x, hx⟩ := e.surjective ⟨w, hw⟩
  have h := mem_map_of_mem f (concrete_power_derived x)
  rwa [hm, map_pow, show f x = w from congrArg Subtype.val hx] at h

end HeinekenWitness.Key
