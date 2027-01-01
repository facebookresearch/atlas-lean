/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.FourthAction
import Mathlib.Tactic

/-!
# Fixed points of the derived subgroups

For a quadratic action on an abelian group, each operator squares
to the identity on the subgroup killed by two. Commutators fix that
subgroup pointwise, and commutators of commutators fix the subgroup
killed by four. For conjugation on a finite normal abelian subgroup
of a group satisfying `PairPowers`, this last subgroup contains the
images of differences for elements of the fourth derived subgroup.
-/

open scoped commutatorElement IsMulCommutative

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G A : Type*} [Group G] [AddCommGroup A] {ρ : G →* AddMonoid.End A}

/-- Composition of the additive operators in a monoid representation. -/
public theorem act_mul (ρ : G →* AddMonoid.End A) (x y : G) (a : A) :
    ρ (x * y) a = ρ x (ρ y a) := by rw [map_mul]; rfl

private theorem square_two (q : Quadratic ρ) (x : G) {a : A} (ha : (2 : ℤ) • a = 0) :
    ρ x (ρ x a) = a := by
  obtain ⟨r, hr⟩ := q x
  have he : ρ x (ρ x a - a) = r • (ρ x a - a) := DFunLike.congr_fun hr a
  have hd : (2 : ℤ) • (ρ x a - a) = 0 := by
    rw [smul_sub, ← map_zsmul, ha, map_zero, sub_zero]
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' r
  · rw [hk, mul_comm, mul_smul, hd, smul_zero] at he
    have hv := congrArg (ρ x⁻¹) he
    rw [← act_mul, inv_mul_cancel, map_one, map_zero] at hv
    have hx : ρ x a = a := sub_eq_zero.mp hv
    rw [hx, hx]
  · rw [hk, add_smul, one_smul, mul_comm, mul_smul, hd, smul_zero, zero_add, map_sub] at he
    have ht := (two_smul ℤ (ρ x a - a)).symm.trans hd
    linear_combination (norm := abel) he + ht

/-- In a quadratic action every commutator fixes each element killed by two. -/
public theorem Quadratic.fixes_two (q : Quadratic ρ) {x : G} (hx : x ∈ commutatorSet G)
    {a : A} (ha : (2 : ℤ) • a = 0) : ρ x a = a := by
  have hi (g : G) {b : A} (hb : (2 : ℤ) • b = 0) : ρ g⁻¹ b = ρ g b := by
    have he := congrArg (ρ g⁻¹) (square_two q g hb)
    rw [← act_mul, inv_mul_cancel, map_one] at he
    exact he.symm
  obtain ⟨g, k, rfl⟩ := hx
  rw [commutatorElement_def, act_mul, hi k ha, act_mul, hi g
    (by rw [← map_zsmul, ha, map_zero]), ← act_mul ρ g k, square_two q _ ha]

private theorem fixed_sum {x y : G} (hx : ∀ b : A, (2 : ℤ) • b = 0 → ρ x b = b)
    (hy : ∀ b : A, (2 : ℤ) • b = 0 → ρ y b = b) {a : A} (ha : (4 : ℤ) • a = 0) :
    ρ x (ρ y a) = ρ x a + ρ y a - a := by
  have he := hx (ρ y a - a) (by
    rw [smul_sub, ← map_zsmul, hy _ (by rw [← mul_smul]; exact ha), sub_self])
  rw [map_sub] at he
  linear_combination (norm := abel) he

/-- In a quadratic action each commutator of two commutators fixes
every element killed by four. -/
public theorem Quadratic.fixes_four (q : Quadratic ρ) {x y : G}
    (hx : x ∈ commutatorSet G) (hy : y ∈ commutatorSet G)
    {a : A} (ha : (4 : ℤ) • a = 0) : ρ ⁅x, y⁆ a = a := by
  have hm (b : A) (hb : (4 : ℤ) • b = 0) : ρ (x * y) b = ρ (y * x) b := by
    have hx' := fun c ↦ @Quadratic.fixes_two _ _ _ _ _ q x hx c
    have hy' := fun c ↦ @Quadratic.fixes_two _ _ _ _ _ q y hy c
    rw [act_mul, act_mul, fixed_sum hx' hy' hb, fixed_sum hy' hx' hb, add_comm]
  rw [commutatorElement_def, mul_assoc _ x⁻¹, act_mul,
    hm _ (by rw [← map_zsmul, ha, map_zero]), ← act_mul,
    show y * x * (x⁻¹ * y⁻¹) = 1 by group, map_one]
  rfl

variable (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Finite H]

private theorem product_zero (h : PairPowers G) {x y : G}
    (hx : x ∈ words G 4) (hy : y ∈ words G 4) :
    diff (action H) x * diff (action H) y = 0 := by
  have hd : y ∈ Subgroup.derivedSeries G 4 := by
    rw [← closure_words]
    exact Subgroup.subset_closure hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  ext1 w
  have hv : (4 : ℤ) • (diff (action H) y w) = 0 := DFunLike.congr_fun (four_diff h H hd) w
  exact sub_eq_zero.mpr (Quadratic.fixes_four (action_scalar h H) (words_comm ha)
    (words_comm hb) hv)

/-- In a group satisfying `PairPowers` the fifth derived subgroup acts
trivially on every finite normal abelian subgroup. -/
public theorem fifth_action (h : PairPowers G) {x : G} (hx : x ∈ Subgroup.derivedSeries G 5) :
    action H x = 1 := by
  rw [← closure_words] at hx
  suffices Subgroup.closure (words G 5) ≤ (action H).ker from this hx
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have he : action H a * action H b = action H b * action H a := by
    have h₁ := product_zero H h ha hb
    have h₂ := product_zero H h hb ha
    unfold diff at h₁ h₂
    simp only [mul_sub, sub_mul, mul_one, one_mul] at h₁ h₂
    linear_combination (norm := abel) h₁ - h₂
  change action H ⁅a, b⁆ = 1
  rw [commutatorElement_def, map_mul, map_mul, map_mul, he,
    mul_assoc _ (action H a), ← map_mul (action H) a,
    mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]

end MathlibExt.GroupTheory.CyclicPairDerived
