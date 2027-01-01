/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Tropical
public import MathlibExt.FieldTheory.HahnSeriesRatAlgClosed
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Hahn series with rational exponents: an absolute value and Gauss norms

The absolute value `x ↦ exp(-order x)` on Hahn series with rational exponents over `ℂ`, the
Gauss norm of a polynomial over them in terms of the orders of its roots, and the resultant of
two polynomials over them in terms of their roots.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open Polynomial

private theorem isAlgClosed_hahnSeries_rat_complex : IsAlgClosed (HahnSeries ℚ ℂ) :=
  HahnSeries.isAlgClosed_rat

attribute [local instance] isAlgClosed_hahnSeries_rat_complex

open Classical in
/-- The function on Hahn series over `ℂ` with rational exponents that sends a nonzero series `x` to
`exp(-ord x)` and `0` to `0`. -/
def hahnAbsFun (x : HahnSeries ℚ ℂ) : ℝ := if x = 0 then 0 else Real.exp (-(x.order : ℝ))

private theorem hahnAbsFun_of_ne {x : HahnSeries ℚ ℂ} (hx : x ≠ 0) :
    hahnAbsFun x = Real.exp (-(x.order : ℝ)) := by
  simp [hahnAbsFun, hx]

private theorem hahnAbsFun_zero : hahnAbsFun 0 = 0 := by simp [hahnAbsFun]

/-- The function `hahnAbsFun` on Hahn series over `ℂ` with rational exponents is nonnegative. -/
theorem hahnAbsFun_nonneg (x : HahnSeries ℚ ℂ) : 0 ≤ hahnAbsFun x := by
  by_cases hx : x = 0
  · rw [hx, hahnAbsFun_zero]
  · rw [hahnAbsFun_of_ne hx]
    exact (Real.exp_pos _).le

/-- **Ultrametric inequality.** For Hahn series `x` and `y` over `ℂ` with rational exponents, the
value of `hahnAbsFun` at `x + y` is at most the maximum of its values at `x` and `y`. -/
theorem hahnAbsFun_add (x y : HahnSeries ℚ ℂ) :
    hahnAbsFun (x + y) ≤ max (hahnAbsFun x) (hahnAbsFun y) := by
  by_cases hx : x = 0
  · simp [hx, hahnAbsFun_zero, hahnAbsFun_nonneg]
  by_cases hy : y = 0
  · simp [hy, hahnAbsFun_zero, hahnAbsFun_nonneg]
  by_cases hxy : x + y = 0
  · rw [hxy, hahnAbsFun_zero]
    exact le_max_of_le_left (hahnAbsFun_nonneg x)
  rw [hahnAbsFun_of_ne hxy, hahnAbsFun_of_ne hx, hahnAbsFun_of_ne hy]
  have h := HahnSeries.min_order_le_order_add hxy
  rcases le_total x.order y.order with h' | h'
  · apply le_max_of_le_left
    apply Real.exp_le_exp.mpr
    rw [min_eq_left h'] at h
    have : (x.order : ℝ) ≤ ((x + y).order : ℝ) := by exact_mod_cast h
    linarith
  · apply le_max_of_le_right
    apply Real.exp_le_exp.mpr
    rw [min_eq_right h'] at h
    have : (y.order : ℝ) ≤ ((x + y).order : ℝ) := by exact_mod_cast h
    linarith

/-- **Absolute value of Hahn series.** The absolute value on Hahn series over `ℂ` with rational
exponents that sends a nonzero series `x` to `exp(-ord x)` and `0` to `0`. -/
def hahnAbs : AbsoluteValue (HahnSeries ℚ ℂ) ℝ where
  toFun := hahnAbsFun
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, hahnAbsFun_zero]
    by_cases hy : y = 0
    · simp [hy, hahnAbsFun_zero]
    rw [hahnAbsFun_of_ne (mul_ne_zero hx hy), hahnAbsFun_of_ne hx, hahnAbsFun_of_ne hy,
      HahnSeries.order_mul hx hy, ← Real.exp_add]
    push_cast
    ring_nf
  nonneg' := hahnAbsFun_nonneg
  eq_zero' x := by
    constructor
    · intro h
      by_contra hx
      rw [hahnAbsFun_of_ne hx] at h
      exact (Real.exp_pos _).ne' h
    · intro h
      rw [h, hahnAbsFun_zero]
  add_le' x y := (hahnAbsFun_add x y).trans
    (max_le_add_of_nonneg (hahnAbsFun_nonneg x) (hahnAbsFun_nonneg y))

/-- The absolute value `hahnAbs` of a nonzero Hahn series `x` over `ℂ` with rational exponents is
`exp(-ord x)`. -/
theorem hahnAbs_apply {x : HahnSeries ℚ ℂ} (hx : x ≠ 0) :
    hahnAbs x = Real.exp (-(x.order : ℝ)) := hahnAbsFun_of_ne hx

private theorem hahnAbs_isNonarchimedean : IsNonarchimedean hahnAbs := hahnAbsFun_add

section GaussNorm

private theorem gaussNorm_X_sub_C (α : HahnSeries ℚ ℂ) {c : ℝ} (hc : 0 < c) :
    (X - C α).gaussNorm hahnAbs c = max (hahnAbs α) c := by
  apply le_antisymm
  · unfold gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rcases i with _ | _ | i
      · simp [coeff_C, coeff_X]
      · simp [coeff_X]
      · simp [coeff_X] at hi
    · exact le_max_of_le_right hc.le
  · apply max_le
    · have := (X - C α).le_gaussNorm hahnAbs hc.le 0
      simpa [coeff_sub, coeff_C, coeff_X] using this
    · have := (X - C α).le_gaussNorm hahnAbs hc.le 1
      simpa [coeff_sub, coeff_C, coeff_X] using this

private theorem gaussNorm_prod_X_sub_C (s : Multiset (HahnSeries ℚ ℂ)) {c : ℝ} (hc : 0 < c) :
    (s.map fun α ↦ X - C α).prod.gaussNorm hahnAbs c = (s.map fun α ↦ max (hahnAbs α) c).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, gaussNorm_C, map_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [gaussNorm_mul hahnAbs_isNonarchimedean hc, gaussNorm_X_sub_C a hc, ih]

/-- **Gauss norm through the roots.** Let `f` be a nonzero polynomial over the Hahn series over `ℂ`
with rational exponents, with nonzero constant coefficient, and let `γ` be a real number. The Gauss
norm of `f` for the absolute value `hahnAbs` and the radius `exp(-γ)` is `exp(-(m + s))`, where `m`
is the order of the leading coefficient of `f` and `s` is the sum of `min (ord α) γ` over the roots
`α` of `f`, with multiplicity. -/
theorem gaussNorm_eq_exp (f : (HahnSeries ℚ ℂ)[X]) (hf : f ≠ 0) (h0 : f.coeff 0 ≠ 0) (γ : ℝ) :
    f.gaussNorm hahnAbs (Real.exp (-γ)) = Real.exp (-((f.leadingCoeff.order : ℝ) +
      (f.roots.map fun α ↦ min (α.order : ℝ) γ).sum)) := by
  have hsplit : Multiset.card f.roots = f.natDegree :=
    (splits_iff_card_roots.mp (IsAlgClosed.splits f))
  have hroot0 : ∀ α ∈ f.roots, α ≠ 0 := by
    intro α hα h
    rw [h, mem_roots hf, IsRoot, ← coeff_zero_eq_eval_zero] at hα
    exact h0 hα
  have hc : 0 < Real.exp (-γ) := Real.exp_pos _
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit]
  rw [gaussNorm_mul hahnAbs_isNonarchimedean hc, gaussNorm_C,
    gaussNorm_prod_X_sub_C _ hc, hahnAbs_apply (leadingCoeff_ne_zero.mpr hf), neg_add,
    Real.exp_add]
  congr 1
  have key : ∀ s : Multiset (HahnSeries ℚ ℂ), (∀ α ∈ s, α ≠ 0) →
      (s.map fun α ↦ max (hahnAbs α) (Real.exp (-γ))).prod =
        Real.exp (-(s.map fun α ↦ min (α.order : ℝ) γ).sum) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα), hahnAbs_apply
        (hs a (Multiset.mem_cons_self a s)), neg_add, Real.exp_add]
      congr 1
      rcases le_total (a.order : ℝ) γ with h | h
      · rw [min_eq_left h, max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h))]
      · rw [min_eq_right h, max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h))]
  exact key _ hroot0

end GaussNorm

section Resultant

/-- **Resultant through the roots.** For polynomials `f` and `g` over an algebraically closed field,
the resultant of `f` and `g` in their degrees is the leading coefficient of `f` to the power
`deg g`, times the leading coefficient of `g` to the power `deg f`, times the product of the
differences `α - β` over the roots `α` of `f` and `β` of `g`, with multiplicity. Degrees are natural
numbers, with the zero polynomial of degree `0` and without roots. -/
theorem resultant_eq_lc_prod_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (f g : K[X]) :
    resultant f g f.natDegree g.natDegree = f.leadingCoeff ^ g.natDegree *
      g.leadingCoeff ^ f.natDegree * ((f.roots ×ˢ g.roots).map fun ij ↦ ij.1 - ij.2).prod := by
  have hfs : Multiset.card f.roots = f.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits f)
  have hgs : Multiset.card g.roots = g.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits g)
  set f₁ := (f.roots.map fun a ↦ X - C a).prod
  set g₁ := (g.roots.map fun a ↦ X - C a).prod
  have hf₁ : f₁.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hg₁ : g₁.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hdf : f₁.natDegree = f.natDegree := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hfs]
  have hdg : g₁.natDegree = g.natDegree := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hgs]
  have e1 : C f.leadingCoeff * f₁ = f := C_leadingCoeff_mul_prod_multiset_X_sub_C hfs
  have e2 : C g.leadingCoeff * g₁ = g := C_leadingCoeff_mul_prod_multiset_X_sub_C hgs
  have e3 : resultant f₁ g₁ f.natDegree g.natDegree = resultant f₁ g₁ := by
    rw [← hdf, ← hdg]
  calc resultant f g f.natDegree g.natDegree
      = resultant (C f.leadingCoeff * f₁) (C g.leadingCoeff * g₁) f.natDegree g.natDegree := by
        rw [e1, e2]
    _ = f.leadingCoeff ^ g.natDegree * (g.leadingCoeff ^ f.natDegree *
          resultant f₁ g₁ f.natDegree g.natDegree) := by
        rw [resultant_C_mul_left, resultant_C_mul_right]
    _ = _ := by
        rw [e3, resultant_eq_prod_roots_sub f₁ g₁ hf₁ hg₁ (IsAlgClosed.splits _)
          (IsAlgClosed.splits _), roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C]
        ring

/-- For polynomials `f` and `g` over the Hahn series over `ℂ` with rational exponents, the resultant
of `f` and `g` in their degrees is the leading coefficient of `f` to the power `deg g`, times the
leading coefficient of `g` to the power `deg f`, times the product of the differences `α - β` over
the roots `α` of `f` and `β` of `g`, with multiplicity. Degrees are natural numbers, with the zero
polynomial of degree `0` and without roots. -/
theorem resultant_eq_lc_prod (f g : (HahnSeries ℚ ℂ)[X]) :
    resultant f g f.natDegree g.natDegree = f.leadingCoeff ^ g.natDegree *
      g.leadingCoeff ^ f.natDegree * ((f.roots ×ˢ g.roots).map fun ij ↦ ij.1 - ij.2).prod :=
  resultant_eq_lc_prod_of_isAlgClosed f g

/-- The product of a finite multiset of nonzero Hahn series over `ℂ` with rational exponents is
nonzero, and its order is the sum of their orders. -/
theorem order_multiset_prod (s : Multiset (HahnSeries ℚ ℂ)) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ s.prod.order = (s.map HahnSeries.order).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have ha := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact ⟨mul_ne_zero ha h1, by rw [HahnSeries.order_mul ha h1, h2]⟩

/-- Let `x` and `y` be nonzero Hahn series over `ℂ` with rational exponents whose leading
coefficients differ if their orders are equal. Then `x - y` is nonzero, and its order is the minimum
of the orders of `x` and `y`. -/
theorem order_sub_eq_min {x y : HahnSeries ℚ ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.order = y.order → x.leadingCoeff ≠ y.leadingCoeff) :
    x - y ≠ 0 ∧ (x - y).order = min x.order y.order := by
  have hxy : x - y ≠ 0 := by
    intro h0
    have : x = y := sub_eq_zero.mp h0
    exact h (by rw [this]) (by rw [this])
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · rcases lt_trichotomy x.order y.order with hlt | heq | hgt
    · rw [min_eq_left hlt.le]
      apply HahnSeries.order_le_of_coeff_ne_zero
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hlt, sub_zero]
      exact fun h0 ↦ hx (HahnSeries.coeff_order_eq_zero.mp h0)
    · rw [heq, min_self]
      apply HahnSeries.order_le_of_coeff_ne_zero
      rw [HahnSeries.coeff_sub, ← heq]
      intro h0
      apply h heq
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq]
      exact sub_eq_zero.mp h0
    · rw [min_eq_right hgt.le]
      apply HahnSeries.order_le_of_coeff_ne_zero
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hgt, zero_sub, neg_ne_zero]
      exact fun h0 ↦ hy (HahnSeries.coeff_order_eq_zero.mp h0)
  · have := HahnSeries.min_order_le_order_add (x := x) (y := -y) (by rwa [← sub_eq_add_neg])
    rwa [HahnSeries.order_neg, ← sub_eq_add_neg] at this

/-- The leading coefficient of the `n`-th power of a Hahn series over `ℂ` with rational exponents is
the `n`-th power of its leading coefficient, for every natural number `n`. -/
theorem leadingCoeff_pow' (x : HahnSeries ℚ ℂ) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

end Resultant

end MathlibExt.AlgebraicGeometry.Bernstein
