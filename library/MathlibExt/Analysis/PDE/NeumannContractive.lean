/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannGraph
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Mass contraction of the Neumann resolvent

Test against smooth approximations of the sign of a smooth approximation of the solution.
The possible negative part of the gradient pairing is controlled by the squared error in
the gradient, divided by the sign regularization parameter.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)}

private def approxSign (ε x : ℝ) := x / √(x ^ 2 + ε ^ 2)

private theorem approxSign_bounds {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |approxSign ε y| ≤ 1 ∧ |y| ≤ y * approxSign ε y + ε := by
  have hr : 0 < √(y ^ 2 + ε ^ 2) := by positivity
  have hx : |y| ≤ √(y ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have he : ε ≤ √(y ^ 2 + ε ^ 2) := by
    exact (Real.sqrt_sq hε.le).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  unfold approxSign
  constructor
  · rwa [abs_div, abs_of_pos hr, div_le_one hr]
  · refine hx.trans ?_
    rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hr]
    nlinarith [Real.sq_sqrt (show 0 ≤ y ^ 2 + ε ^ 2 by positivity)]

private theorem approxSign_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∃ b : ℝ, HasDerivAt (approxSign ε) b x ∧ 0 ≤ b ∧ ε * b ≤ 1 := by
  let r := √(x ^ 2 + ε ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨ε ^ 2 / r ^ 3, ?_, by positivity, ?_⟩
  · have hd := (hasDerivAt_id' x).div
      ((((hasDerivAt_id' x).pow 2).add_const (ε ^ 2)).sqrt (by dsimp; positivity)) hr.ne'
    convert hd using 1
    · ext y; simp [approxSign]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change ε ^ 2 / r ^ 3 = (1 * r - x * (2 * x * 1 / (2 * r))) / r ^ 2
    field_simp
    nlinarith
  · rw [← mul_div_assoc, div_le_one (by positivity), ← pow_succ']
    exact pow_le_pow_left₀ hε.le (by nlinarith) _

private theorem value_error {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ε * |x| ≤ ε * (x * approxSign ε y) + 2 * ε ^ 2 + (x - y) ^ 2 := by
  obtain ⟨ha, hb⟩ := approxSign_bounds hε y
  have he : -(x - y) * approxSign ε y ≤ |x - y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) ha
  have hh : |x| ≤ x * approxSign ε y + ε + 2 * |x - y| := by
    linarith only [he, hb, abs_sub_abs_le_abs_sub x y]
  nlinarith only [mul_le_mul_of_nonneg_left hh hε.le, sq_nonneg (ε - |x - y|), sq_abs (x - y)]

private theorem gradient_error {ε b : ℝ} (h : 0 ≤ b) (h' : ε * b ≤ 1) (hε : 0 < ε)
    (x y : ℝ) : -(x - y) ^ 2 ≤ ε * (x * (b * y)) := by
  nlinarith only [mul_nonneg (mul_nonneg hε.le h) (show 0 ≤ x * y + (x - y) ^ 2 by
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]),
    mul_le_mul_of_nonneg_right h' (sq_nonneg (x - y))]

private theorem approx_test {ε : ℝ} (hε : 0 < ε) {φ : E n → ℝ}
    (hφ : IsTestFunctionOn univ φ) : IsTestFunctionOn univ (approxSign ε ∘ φ) := by
  have hd : ContDiff ℝ ∞ (approxSign ε) := contDiff_id.div
    (((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by dsimp; positivity))
    (fun x => by dsimp; positivity)
  exact ⟨hd.comp hφ.1, hφ.2.1.comp_left (by simp [approxSign]), subset_univ _⟩

/-- Integral of the absolute value of a real L² class on `U`. -/
@[expose] public def mass (u : ScalarL2 U) := ∫ x in U, |u x|

private theorem inner_le_mass [IsFiniteMeasure ((volume : Measure (E n)).restrict U)]
    (u v : ScalarL2 U) (hv : ∀ᵐ x ∂volume.restrict U, |v x| ≤ 1) : ⟪u, v⟫ ≤ mass u := by
  rw [pairing (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl]
  refine integral_mono_ae ((Lp.memLp u).integrable_mul (Lp.memLp v))
    (((Lp.memLp u).integrable (by norm_num)).abs) ?_
  filter_upwards [hv] with x hx
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_of_le_one_right
    (abs_nonneg _) hx))

private theorem mass_error [IsFiniteMeasure ((volume : Measure (E n)).restrict U)]
    (u : ScalarL2 U) {φ : E n → ℝ} (hφ : IsTestFunctionOn univ φ) {ε : ℝ} (hε : 0 < ε) :
    ε * mass u ≤ ε * ⟪u, test U (approx_test hε hφ)⟫ +
      volume.real U * (2 * ε ^ 2) + ‖u - test U hφ‖ ^ 2 := by
  let v := test U hφ
  let w := test U (approx_test hε hφ)
  have hi := (Lp.memLp u).integrable_mul (Lp.memLp w)
  have hj := (Lp.memLp (u - v)).integrable_mul (Lp.memLp (u - v))
  have H : (∫ x in U, ε * |u x|) ≤ ∫ x in U, ε * (u x * w x) +
      2 * ε ^ 2 + ((u - v) x * (u - v) x) := by
    refine integral_mono_ae ((((Lp.memLp u).integrable (by norm_num)).abs).const_mul ε)
      (((hi.const_mul ε).add (integrable_const _)).add hj) ?_
    filter_upwards [test_ae U hφ, test_ae U (approx_test hε hφ), Lp.coeFn_sub u v]
      with x hx hy hz
    change ε * |u x| ≤ ε * (u x * w x) + 2 * ε ^ 2 + ((u - v) x * (u - v) x)
    change v x = _ at hx
    change w x = _ at hy
    rw [hy, hz, Pi.sub_apply, hx, ← sq]
    exact value_error hε _ _
  erw [integral_const_mul, integral_add ((hi.const_mul ε).add (integrable_const _)) hj,
    integral_add (hi.const_mul ε) (integrable_const _), integral_const_mul, setIntegral_const,
    smul_eq_mul] at H
  rw [← real_inner_self_eq_norm_sq, pairing (a := u) (b := w) EventuallyEq.rfl EventuallyEq.rfl,
    pairing (a := u - v) (b := u - v) EventuallyEq.rfl EventuallyEq.rfl]
  exact H

private theorem grad_error (g : Grad U) {φ : E n → ℝ}
    (hφ : IsTestFunctionOn univ φ) {ε : ℝ} (hε : 0 < ε) :
    -‖g - testGrad U hφ‖ ^ 2 ≤ ε * ⟪g, testGrad U (approx_test hε hφ)⟫ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let v := testGrad U hφ i
  let w := testGrad U (approx_test hε hφ) i
  rw [PiLp.sub_apply, pairing (a := g i - v) (b := g i - v) EventuallyEq.rfl EventuallyEq.rfl,
    pairing (a := g i) (b := w) EventuallyEq.rfl EventuallyEq.rfl, ← integral_neg,
    ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp (g i - v)).integrable_mul (Lp.memLp (g i - v))).neg
    (((Lp.memLp (g i)).integrable_mul (Lp.memLp w)).const_mul ε) ?_
  filter_upwards [testGrad_ae U hφ i, testGrad_ae U (approx_test hε hφ) i, Lp.coeFn_sub (g i) v]
    with x hx hy hz
  obtain ⟨b, hb, hb₀, hb₁⟩ := approxSign_deriv hε (φ x)
  have h := (hb.comp_hasFDerivAt x ((hφ.1.differentiable (by simp)) x).hasFDerivAt).fderiv
  change v x = _ at hx
  change w x = _ at hy
  change -((g i - v) x * (g i - v) x) ≤ ε * (g i x * w x)
  rw [hz, Pi.sub_apply, hx, hy, ← sq]
  simp only [partialDeriv, h, smul_apply, smul_eq_mul]
  exact gradient_error hb₀ hb₁ hε _ _

/-- On a smooth bounded domain, every solution with L² weak gradient to the
positive-step Neumann resolvent equation with L² input has L¹ norm at most
that of the input. -/
public theorem mass_le (hU : IsSmoothBoundedDomain U) {s : ℝ} (hs : 0 < s)
    {f u : ScalarL2 U} {g : Grad U} (hu : HasGradient u g)
    (h : ∀ (v : ScalarL2 U) (d : Grad U), HasGradient v d →
      ⟪u, v⟫ + s * ⟪g, d⟫ = ⟪f, v⟫) :
    mass u ≤ mass f := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  obtain ⟨φ, hφ, hv, hd⟩ := hu.approx hU
  have H (ε : ℝ) (hε : 0 < ε) : mass u ≤ mass f + 2 * volume.real U * ε := by
    have hx (k : ℕ) :
        ε * mass u ≤ ε * (mass f + 2 * volume.real U * ε) +
          ‖u - test U (hφ k)‖ ^ 2 + s * ‖g - testGrad U (hφ k)‖ ^ 2 := by
      have he := h _ _ (hasGradient_test U (approx_test hε (hφ k)))
      have ht := inner_le_mass f (test U (approx_test hε (hφ k))) (by
        filter_upwards [test_ae U (approx_test hε (hφ k))] with x hx
        rw [hx]
        exact (approxSign_bounds hε _).1)
      linarith only [mass_error u (hφ k) hε, mul_le_mul_of_nonneg_left
        (grad_error g (hφ k) hε) hs.le, mul_le_mul_of_nonneg_left (he.le.trans ht) hε.le]
    apply le_of_mul_le_mul_left _ hε
    have ht := ((tendsto_const_nhds (x := ε * (mass f + 2 * volume.real U * ε))).add
      (((tendsto_const_nhds (x := u)).sub hv).norm.pow 2)).add
        ((((tendsto_const_nhds (x := g)).sub hd).norm.pow 2).const_mul s)
    simpa using ge_of_tendsto' ht hx
  have ht : Tendsto (fun ε : ℝ => mass f + 2 * volume.real U * ε) (𝓝[>] 0) (𝓝 (mass f)) := by
    simpa using (tendsto_const_nhds (x := mass f)).add
      ((show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2 * volume.real U))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono H)

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
