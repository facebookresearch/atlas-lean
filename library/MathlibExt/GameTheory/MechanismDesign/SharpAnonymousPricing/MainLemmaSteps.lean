/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Realization
public import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
public import MathlibExt.GameTheory.MechanismDesign.EqualRevenueMerge

@[expose] public section

/-! # Main Lemma 1 steps at the level of instances

For the chop step, under the curve-shape hypotheses and the secant bound
`r(a) - r(0) ≤ a(1 + r₀)`, the transformed instance earns no more at each price `p > 1`.
Merging nonnegative equal-revenue scales earns no more at each `p > 0`. With `tailorLaw`
(Lemma 2) these are the AP-feasibility halves of the reductions; the objective halves are
the virtual-law and endpoint-mass identities (`virtualQuantile_chop`,
`chop_zero_add_addTail_zero`, `virtualQuantile_equalRevenue`). -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- The value law `valueLaw (fun q => b * (1 - q))` induced by the linear curve `q ↦ b * (1 -
q)`. -/
noncomputable def equalRevenueLaw (b : ℝ) : Measure ℝ := valueLaw (fun q => b * (1 - q))

/-- For any real `b`, the affine function `q ↦ b * (1 - q)` is concave on `[0, 1]`. -/
lemma equalRevenue_concave (b : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b * (1 - q)) :=
  ⟨convex_Icc 0 1, fun x _ y _ u v _ _ huv => le_of_eq (by
    simp only [smul_eq_mul]; have : v = 1 - u := by linarith
    subst this; ring)⟩

/-- For `b ≥ 0` and `p > 0`, `leftCDF (equalRevenueLaw b) p = p / (p + b)`. -/
lemma leftCDF_equalRevenueLaw {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) :
    leftCDF (equalRevenueLaw b) p = p / (p + b) := by
  rw [equalRevenueLaw, leftCDF_valueLaw (equalRevenue_concave b) (by fun_prop) (by simpa using hb),
    sellQuantile_equalRevenue hb hp]
  have : 0 < p + b := by linarith
  field_simp; ring

/-- For `b ≥ 0`, `equalRevenueLaw b` satisfies `SharpAnonymousPricing.IsRegular`. -/
theorem isRegular_equalRevenueLaw {b : ℝ} (hb : 0 ≤ b) : IsRegular (equalRevenueLaw b) :=
  (isRegular_valueLaw (equalRevenue_concave b) (by fun_prop) (by simpa using hb) (by simp)).1

/-- Unfolds `apRevenueAt (Fin.cons μ₀ (Fin.cons μ₁ ν)) p` as `p * (1 - leftCDF μ₀ p * leftCDF μ₁
p * ∏ i, leftCDF (ν i) p)`. -/
lemma apRevenueAt_cons_cons {n : ℕ} (μ₀ μ₁ : Measure ℝ) (ν : Fin n → Measure ℝ) (p : ℝ) :
    apRevenueAt (Fin.cons μ₀ (Fin.cons μ₁ ν) : Fin (n + 2) → Measure ℝ) p =
      p * (1 - leftCDF μ₀ p * leftCDF μ₁ p * ∏ i, leftCDF (ν i) p) := by
  unfold apRevenueAt
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Instance-level AP feasibility for the chop step.** Let `ν i` be probability measures, `r`
be concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `0 < a < 1`, monotone on `[0, a]`, linear
from `(a, r(a))` to `(1, 0)`, `r₀ ≥ 0`, and `r(a) - r(0) ≤ a * (1 + r₀)`. Then for every price
`p > 1`, replacing `(equalRevenueLaw r₀, valueLaw r)` by `(equalRevenueLaw (r₀ + r 0), valueLaw
(chop r a))` does not increase `apRevenueAt`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.2, proof of Lemma 6 (sufficient condition for the AP-feasibility step;
the stated lemma concerns the initial right derivative in a worst-case instance). -/
theorem chop_apRevenueAt_le {n : ℕ} (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {r : ℝ → ℝ} {a : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hslope : r a - r 0 ≤ a * (1 + r₀)) {p : ℝ} (hp : 1 < p) :
    apRevenueAt (Fin.cons (equalRevenueLaw (r₀ + r 0)) (Fin.cons (valueLaw (chop r a)) ν)) p ≤
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) (Fin.cons (valueLaw r) ν)) p := by
  have hp0 : 0 < p := by linarith
  rw [apRevenueAt_cons_cons, apRevenueAt_cons_cons, leftCDF_equalRevenueLaw hr₀ hp0,
    leftCDF_equalRevenueLaw (by linarith) hp0, leftCDF_valueLaw hr hc h0,
    leftCDF_valueLaw (concaveOn_chop hr ha0.le ha1 hmono) (continuousOn_chop hc ha0.le ha1.le)
      (by rw [chop_zero hr ha0.le ha1 hmono])]
  have key := chop_feasible hr hc h0 ha0 ha1 hmono hlin hr₀ hslope hp
  have hP : 0 ≤ ∏ i, leftCDF (ν i) p := Finset.prod_nonneg fun i _ => measureReal_nonneg
  have := mul_le_mul_of_nonneg_right key hP
  nlinarith

/-- **Instance-level AP feasibility for merging equal-revenue buyers (Step I of Main Lemma 1).**
For nonnegative scales `b i ≥ 0` (`i : Fin m`), probability measures `ν j`, and any price `p >
0`, replacing the `m` buyers `equalRevenueLaw (b i)` by one buyer `equalRevenueLaw (∑ i, b i)`
satisfies `apRevenueAt (Fin.cons (equalRevenueLaw (∑ i, b i)) ν) p ≤ p * (1 - (∏ i, leftCDF
(equalRevenueLaw (b i)) p) * ∏ j, leftCDF (ν j) p)`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.2 (Main Lemma 1, Step I: Special Buyer). -/
theorem merge_apRevenueAt_le {m n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {p : ℝ} (hp : 0 < p) :
    apRevenueAt (Fin.cons (equalRevenueLaw (∑ i, b i)) ν : Fin (n + 1) → Measure ℝ) p ≤
      p * (1 - (∏ i, leftCDF (equalRevenueLaw (b i)) p) * ∏ i, leftCDF (ν i) p) := by
  unfold apRevenueAt
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [leftCDF_equalRevenueLaw (Finset.sum_nonneg fun i _ => hb i) hp]
  simp_rw [leftCDF_equalRevenueLaw (hb _) hp]
  have key := prod_equalRevenue_le Finset.univ (fun i _ => hb i) hp
  have hP : 0 ≤ ∏ i, leftCDF (ν i) p := Finset.prod_nonneg fun i _ => measureReal_nonneg
  have := mul_le_mul_of_nonneg_right key hP
  nlinarith

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
