/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRegular

/-!
# A differential test for multiple fibres

On a smooth Weierstrass curve over algebraically closed `k`, suppose the nonzero product `four r t`
for four distinct constants has order divisible by five at all normalised places trivial on `k`. At
such places where the tangent derivation is regular, we bound the square of the derivative divided
by the product.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WithZero WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Product of four linear factors in the given extension field. -/
def four (r : Fin 4 → k) (t : K) := ∏ j, (t - algebraMap k K (r j))

private theorem val_const {v : DV K} (hc : TrivialOn k v) (a : k) : v (algebraMap k K a) ≤ 1 :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one v a

private theorem val_pole {v : DV K} (hc : TrivialOn k v) (r : Fin 4 → k) {t : K}
    (h : 1 < v t) : v (four r t) = v t ^ 4 := by
  rw [four, map_prod]
  have he (j : Fin 4) : v (t - algebraMap k K (r j)) = v t :=
    v.map_sub_eq_of_lt_left ((val_const hc _).trans_lt h)
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem val_finite {v : DV K} (hc : TrivialOn k v) {r : Fin 4 → k}
    (hr : Function.Injective r) {t : K} (h : v t ≤ 1) :
    v (four r t) = 1 ∨ ∃ j, v (four r t) = v (t - algebraMap k K (r j)) ∧ v (four r t) < 1 := by
  let i := algebraMap k K
  have hle (j : Fin 4) := v.map_sub_le h (val_const hc (r j))
  by_cases he : ∀ j, v (t - i (r j)) = 1
  · left
    rw [four, map_prod]
    exact Finset.prod_eq_one (fun j _ => he j)
  push Not at he
  obtain ⟨j, hj⟩ := he
  have hj' : v (t - i (r j)) < 1 := lt_of_le_of_ne (hle j) hj
  have heq : v (four r t) = v (t - i (r j)) := by
    rw [four, map_prod]
    apply Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
    intro m _ hm
    have h₁ : v (i (r j) - i (r m)) = 1 := by
      rw [← map_sub]; exact hc.eq_one _ (sub_ne_zero.mpr (hr.ne hm.symm))
    change v (t - i (r m)) = 1
    rw [show t - i (r m) = t - i (r j) + (i (r j) - i (r m)) by ring,
      v.map_add_eq_of_lt_right (hj'.trans_eq h₁.symm), h₁]
  exact .inr ⟨j, heq, heq.trans_lt hj'⟩

private theorem test_bounded {v : DV K} {D : Derivation k K K} (hc : TrivialOn k v)
    (hs : Function.Surjective v) (hd : RegularDerivative v D) {r : Fin 4 → k}
    (hr : Function.Injective r) {t : K} (ht : four r t ≠ 0)
    (hv : ∃ z : K, v (four r t) = v z ^ 5) :
    v ((D t) ^ 2 / four r t) ≤ 1 ∧ (1 < v t → v ((D t) ^ 2 / four r t) < 1) := by
  have hn := (Valuation.ne_zero_iff v).mpr ht
  have hq := hd.controlled hs
  obtain ⟨z, hz⟩ := hv
  have hnz : v z ≠ 0 := by
    intro h
    rw [hz, h, zero_pow (by decide : 5 ≠ 0)] at hn
    exact hn rfl
  let m := (v z).log
  have hm : v (four r t) = exp (5 * m) := by
    rw [hz, ← exp_log hnz, ← exp_nsmul, nsmul_eq_mul]; rfl
  rw [v.map_div, map_pow, div_le_one₀ (pos_of_ne_zero hn), div_lt_one₀ (pos_of_ne_zero hn)]
  by_cases h : 1 < v t
  · have hvt := exp_log (zero_lt_one.trans h).ne'
    have hp := val_pole hc r h
    rw [hm, ← hvt, ← exp_nsmul, nsmul_eq_mul, exp_injective.eq_iff] at hp
    have h' := h
    rw [← hvt, ← exp_zero, exp_lt_exp] at h'
    have hh : v (D t) ^ 2 < v (four r t) := by
      apply lt_of_le_of_lt (pow_le_pow_left₀ zero_le (hq t) 2)
      rw [hm, ← hvt, ← exp_add, ← exp_nsmul, nsmul_eq_mul, exp_lt_exp]
      norm_num at hp ⊢
      omega
    exact ⟨hh.le, fun _ => hh⟩
  refine ⟨?_, fun h' => (h h').elim⟩
  rcases val_finite hc hr (le_of_not_gt h) with he | ⟨j, he, hl⟩
  · rw [he]
    exact pow_le_one₀ zero_le (hd t (le_of_not_gt h))
  · have h₁ := hq (t - algebraMap k K (r j))
    rw [map_sub, D.map_algebraMap, sub_zero, ← he, hm, ← exp_add] at h₁
    apply le_trans (pow_le_pow_left₀ zero_le h₁ 2)
    rw [hm, ← exp_nsmul, nsmul_eq_mul, exp_le_exp]
    rw [hm, ← exp_zero, exp_lt_exp] at hl
    norm_num
    omega

/-- On a smooth Weierstrass curve over an algebraically closed field, suppose `four r t ≠ 0` for
four distinct constants and its order is divisible by five at every normalised place trivial on the
base. Then the tangent derivative of `t` vanishes. -/
theorem derivative_zero_of_multiple (W : WeierstrassCurve k) [IsAlgClosed k] [W.IsElliptic]
    {D : Derivation k W.toAffine.FunctionField W.toAffine.FunctionField} (hd : Tangent W D)
    {r : Fin 4 → k} (hr : Function.Injective r) {t : W.toAffine.FunctionField}
    (ht : four r t ≠ 0) (hm : ∀ v : DV W.toAffine.FunctionField, TrivialOn k v →
      Function.Surjective v → ∃ z, v (four r t) = v z ^ 5) : D t = 0 := by
  let K := W.toAffine.FunctionField
  let g := D t ^ 2 / four r t
  obtain ⟨c, hc⟩ := bounded_constant W hd g fun v h₀ h₁ h₂ =>
    (test_bounded h₀ h₁ h₂ hr ht (hm v h₀ h₁)).1
  by_cases h : c = 0
  · have he : D t ^ 2 = 0 := by
      rw [h, map_zero] at hc
      exact (div_eq_zero_iff.mp hc).resolve_right ht
    exact sq_eq_zero_iff.mp he
  obtain ⟨b, hb⟩ := bounded_constant W hd t fun v h₀ h₁ h₂ => by
    by_contra! h'
    have hl : v g < 1 := (test_bounded h₀ h₁ h₂ hr ht (hm v h₀ h₁)).2 h'
    rw [hc, h₀.eq_one _ h] at hl
    exact lt_irrefl _ hl
  rw [hb, D.map_algebraMap]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
