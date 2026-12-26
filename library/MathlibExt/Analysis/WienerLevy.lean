/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval.Analysis.WienerLevy` in leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest
`manifests/problems/wiener_levy_analytic_calculus.toml`, rev 1, submitter Kim Morrison,
status archived), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0); lean-eval ships no `NOTICE` file.
The adapted portions are the definition `InWienerAlgebra` and the statement of
`wiener_levy_analytic_calculus` only; the proof is new.
-/

module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Order.Hom.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable
public import MathlibExt.Analysis.Fourier.AddCircle.FourierUniqueness
public import MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF

@[expose] public section

namespace MathlibExt.Analysis.WienerLevyWanted
namespace Analysis.WienerLevy

/-!
# Wiener–Lévy theorem (analytic functional calculus)

§226 of Oliver Knill's *Some Fundamental Theorems in Mathematics*. The
Wiener–Lévy theorem: if `φ` is complex-analytic on a neighbourhood of the
range of a Wiener-algebra function `f`, then the composition `φ ∘ f` is again
in the Wiener algebra.

The proof builds the Wiener algebra as a commutative complex Banach algebra
whose characters are the point evaluations. Near each point `x₀` of the circle,
the function `(f - f x₀) · τ`, for a smooth bump `τ` equal to `1` near `x₀`, has
spectral radius smaller than the radius of convergence of the Taylor series of
`φ` at `f x₀`, so by Gelfand's formula that series converges in the Wiener
algebra. The local pieces are glued with finitely many smooth bumps, whose sum
is inverted in the Wiener algebra.

## Main results

* `InWienerAlgebra`: a continuous function on the circle lies in the Wiener
  algebra when its Fourier coefficients are summable.
* `wiener_levy_analytic_calculus`: the Wiener–Lévy theorem.
-/

open Set
open scoped ComplexConjugate Real

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

set_option linter.dupNamespace false in
/-- **Wiener algebra on the circle.** Let $T > 0$. A continuous function
$f : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ lies in the Wiener algebra when the family of its
Fourier coefficients $\hat f(n) = \frac{1}{T} \int_0^T f(x) e^{-2\pi i n x / T} \, dx$,
$n \in \mathbb{Z}$, is summable in $\mathbb{C}$.

For complex families, summability is equivalent to $\sum_{n \in \mathbb{Z}} |\hat f(n)| < \infty$,
so these are the functions with absolutely convergent Fourier series. -/
def InWienerAlgebra (f : C(AddCircle T, ℂ)) : Prop :=
  Summable (AddCircle.fourierCoeff f)

open MathlibExt.Analysis.WienerOneOverFWanted.Analysis.WienerOneOverF
  (wienerSubalgebra wiener_inverse_closed exists_comp_of_hasFPowerSeriesOnBall)

section Helpers

open Filter Topology
open scoped NNReal ENNReal
open MathlibExt.Analysis.Fourier.AddCircle.FourierUniqueness

/-- The real part of the first Fourier character, centred at `x₀`. -/
private def cosAt (x₀ x : AddCircle T) : ℝ := (AddCircle.fourier 1 (x - x₀) : ℂ).re

omit [Fact (0 < T)] in
private theorem continuous_cosAt (x₀ : AddCircle T) : Continuous (cosAt x₀) :=
  Complex.continuous_re.comp ((AddCircle.fourier 1).continuous.comp (continuous_sub_right x₀))

omit [Fact (0 < T)] in
private theorem cosAt_coe (y₀ y : ℝ) :
    cosAt (y₀ : AddCircle T) (y : AddCircle T) = Real.cos (2 * π * (y - y₀) / T) := by
  rw [cosAt, ← AddCircle.coe_sub, AddCircle.fourier_coe_apply]
  have h : 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((y - y₀ : ℝ) : ℂ) / (T : ℂ)
      = ((2 * π * (y - y₀) / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

omit [Fact (0 < T)] in
private theorem norm_fourier_one (z : AddCircle T) : ‖(AddCircle.fourier 1 z : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

omit [Fact (0 < T)] in
private theorem cosAt_le_one (x₀ x : AddCircle T) : cosAt x₀ x ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_fourier_one _).le

omit [Fact (0 < T)] in
private theorem cosAt_self (x₀ : AddCircle T) : cosAt x₀ x₀ = 1 := by
  rw [cosAt, sub_self, fourier_eval_zero, Complex.one_re]

private theorem eq_of_cosAt_eq_one {x₀ x : AddCircle T} (h : cosAt x₀ x = 1) : x = x₀ := by
  have hT : T ≠ 0 := ne_of_gt (Fact.out : (0 : ℝ) < T)
  set z : ℂ := AddCircle.fourier 1 (x - x₀) with hz
  have hre : z.re = 1 := h
  have him : z.im = 0 :=
    Complex.abs_re_eq_norm.mp (by rw [hre, hz, norm_fourier_one, abs_one])
  have hz1 : z = 1 := Complex.ext (by simpa using hre) (by simpa using him)
  have hc : AddCircle.toCircle (x - x₀) = AddCircle.toCircle (0 : AddCircle T) := by
    rw [AddCircle.toCircle_zero]
    apply Circle.ext
    rw [← fourier_one, ← hz, hz1, Circle.coe_one]
  exact sub_eq_zero.mp (AddCircle.injective_toCircle hT hc)

/-- Points where `cosAt x₀` is close enough to `1` lie in a given neighbourhood
of `x₀`. -/
private theorem exists_cosAt_mem_of_isOpen (x₀ : AddCircle T) {V : Set (AddCircle T)}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) : ∃ m < 1, ∀ x, m < cosAt x₀ x → x ∈ V := by
  rcases (Vᶜ).eq_empty_or_nonempty with h | h
  · refine ⟨0, zero_lt_one, fun x _ => ?_⟩
    by_contra hx
    have hx' : x ∈ Vᶜ := hx
    rw [h] at hx'
    exact hx'
  · obtain ⟨x₁, hx₁, hmax⟩ :=
      hV.isClosed_compl.isCompact.exists_isMaxOn h (continuous_cosAt x₀).continuousOn
    refine ⟨cosAt x₀ x₁, lt_of_le_of_ne (cosAt_le_one _ _) fun h1 => ?_, fun x hx => ?_⟩
    · exact hx₁ ((eq_of_cosAt_eq_one h1).symm ▸ hx₀)
    · by_contra hxV
      exact absurd (isMaxOn_iff.mp hmax x hxV) (not_le.mpr hx)

/-- A smooth step from `0` (for `t ≤ α`) to `1` (for `t ≥ β`). -/
private def step (α β t : ℝ) : ℝ := Real.smoothTransition ((t - α) / (β - α))

private theorem step_nonneg (α β t : ℝ) : 0 ≤ step α β t := Real.smoothTransition.nonneg _

private theorem step_le_one (α β t : ℝ) : step α β t ≤ 1 := Real.smoothTransition.le_one _

private theorem step_eq_zero {α β t : ℝ} (hαβ : α < β) (ht : t ≤ α) : step α β t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hαβ).le)

private theorem step_eq_one {α β t : ℝ} (hαβ : α < β) (ht : β ≤ t) : step α β t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hαβ)).mpr (by linarith))

/-- A smooth bump on the circle: `step α β ∘ cosAt x₀`, as a complex function. -/
private def bump (x₀ : AddCircle T) (α β : ℝ) : C(AddCircle T, ℂ) :=
  ⟨fun x => (step α β (cosAt x₀ x) : ℂ),
    Complex.continuous_ofReal.comp (Real.smoothTransition.continuous.comp
      (((continuous_cosAt x₀).sub continuous_const).div_const _))⟩

omit [Fact (0 < T)] in
private theorem bump_apply (x₀ : AddCircle T) (α β : ℝ) (x : AddCircle T) :
    bump x₀ α β x = (step α β (cosAt x₀ x) : ℂ) := rfl

open MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable in
/-- The lift of a periodic continuous function agrees with it everywhere. -/
private theorem liftPeriodicContinuousMap_coe {F : ℝ → ℂ} (hper : Function.Periodic F T)
    (hcont : Continuous F) (y : ℝ) :
    liftPeriodicContinuousMap hper hcont (y : AddCircle T) = F y := by
  have hT : 0 < T := Fact.out
  have hm := toIocMod_mem_Ioc hT 0 y
  rw [zero_add] at hm
  have hy : toIocMod hT 0 y = y - toIocDiv hT 0 y • T := by
    rw [← self_sub_toIocMod hT 0 y, sub_sub_cancel]
  have hcoe : ((toIocMod hT 0 y : ℝ) : AddCircle T) = (y : AddCircle T) := by
    rw [hy, AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff T).mpr ⟨_, rfl⟩
  rw [← hcoe, liftPeriodicContinuousMap_apply hper hcont hm, hy, hper.sub_zsmul_eq]

open MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable in
/-- Smooth bumps lie in the Wiener algebra. -/
private theorem bump_mem (x₀ : AddCircle T) (α β : ℝ) : InWienerAlgebra (bump x₀ α β) := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  have hT : 0 < T := Fact.out
  set F : ℝ → ℂ := fun y => (step α β (Real.cos (2 * π * (y - y₀) / T)) : ℂ) with hFdef
  have hper : Function.Periodic F T := by
    intro y
    simp only [hFdef]
    rw [show 2 * π * (y + T - y₀) / T = 2 * π * (y - y₀) / T + 2 * π by
      field_simp
      ring, Real.cos_add_two_pi]
  have hF : ContDiff ℝ 1 F := by
    have h1 : ContDiff ℝ 1 (fun y : ℝ => Real.cos (2 * π * (y - y₀) / T)) :=
      Real.contDiff_cos.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
    have h2 : ContDiff ℝ 1 (fun y => step α β (Real.cos (2 * π * (y - y₀) / T))) :=
      Real.smoothTransition.contDiff.comp ((h1.sub contDiff_const).div_const _)
    exact Complex.ofRealCLM.contDiff.comp h2
  have hderiv : ∀ y, HasDerivAt F (deriv F y) y :=
    fun y => ((hF.differentiable one_ne_zero) y).hasDerivAt
  have hsum := summable_fourierCoeffOn_of_hasDerivAt hT hper hderiv (hF.continuous_deriv le_rfl)
  have heq : bump (y₀ : AddCircle T) α β = liftPeriodicContinuousMap hper hF.continuous := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [liftPeriodicContinuousMap_coe]
    exact congrArg (fun t : ℝ => ((step α β t : ℝ) : ℂ)) (cosAt_coe y₀ y)
  change Summable (AddCircle.fourierCoeff (bump _ α β))
  rw [heq, funext (fourierCoeff_liftPeriodicContinuousMap hT hper hF.continuous)]
  exact hsum

/-- **Local step.** Near every point `x₀`, the function `φ ∘ f` agrees with a
function of the Wiener algebra on the support of a nonnegative Wiener bump that
is positive at `x₀`. -/
private theorem exists_local (f : C(AddCircle T, ℂ)) (hf : InWienerAlgebra f) {φ : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hrange : range f ⊆ U) (hφ : AnalyticOnNhd ℂ φ U)
    (x₀ : AddCircle T) :
    ∃ σ g : C(AddCircle T, ℂ), InWienerAlgebra σ ∧ InWienerAlgebra g ∧
      (∀ x, 0 ≤ (σ x).re) ∧ 0 < (σ x₀).re ∧ (∀ x, σ x ≠ 0 → g x = φ (f x)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (f x₀) (hrange ⟨x₀, rfl⟩)
  let R : ℝ≥0 := ⟨ε / 2, by positivity⟩
  let r : ℝ≥0 := ⟨ε / 4, by positivity⟩
  have hR : 0 < R := NNReal.coe_pos.mp (by change (0 : ℝ) < ε / 2; positivity)
  have hdiff : DifferentiableOn ℂ φ (Metric.closedBall (f x₀) R) :=
    hφ.differentiableOn.mono ((Metric.closedBall_subset_ball
      (by change ε / 2 < ε; linarith)).trans hball)
  have hps := hdiff.hasFPowerSeriesOnBall hR
  have hrR : (r : ℝ≥0∞) < R :=
    ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by change ε / 4 < ε / 2; linarith))
  let V : Set (AddCircle T) := {x | ‖f x - f x₀‖ < ε / 4}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hx₀V : x₀ ∈ V := by
    change ‖f x₀ - f x₀‖ < ε / 4
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨m, hm1, hmV⟩ := exists_cosAt_mem_of_isOpen x₀ hV hx₀V
  have hmα : m < (m + 1) / 2 := by linarith
  have hαβ : (m + 1) / 2 < ((m + 1) / 2 + 1) / 2 := by linarith
  have hβ1 : ((m + 1) / 2 + 1) / 2 < 1 := by linarith
  set α := (m + 1) / 2
  set β := (α + 1) / 2
  let h : C(AddCircle T, ℂ) := (f - algebraMap ℂ _ (f x₀)) * bump x₀ α β
  have hmem : InWienerAlgebra h := (wienerSubalgebra (T := T)).mul_mem
    ((wienerSubalgebra (T := T)).sub_mem hf ((wienerSubalgebra (T := T)).algebraMap_mem (f x₀)))
    (bump_mem x₀ α β)
  have hh : ∀ x, h x = (f x - f x₀) * bump x₀ α β x := fun x => rfl
  have hbound : ∀ x, ‖h x‖ ≤ r := by
    intro x
    rw [hh, bump_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (step_nonneg _ _ _)]
    by_cases hc : α < cosAt x₀ x
    · have hx : ‖f x - f x₀‖ < ε / 4 := hmV x (hmα.trans hc)
      calc ‖f x - f x₀‖ * step α β (cosAt x₀ x) ≤ ‖f x - f x₀‖ * 1 :=
            mul_le_mul_of_nonneg_left (step_le_one _ _ _) (norm_nonneg _)
        _ ≤ (r : ℝ) := by
            change ‖f x - f x₀‖ * 1 ≤ ε / 4
            linarith
    · rw [step_eq_zero hαβ (not_lt.mp hc), mul_zero]
      exact r.2
  obtain ⟨g, hg, hgx⟩ := exists_comp_of_hasFPowerSeriesOnBall h hmem hps hrR hbound
  refine ⟨bump x₀ β 1, g, bump_mem x₀ β 1, hg, fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [bump_apply, Complex.ofReal_re]
    exact step_nonneg _ _ _
  · rw [bump_apply, Complex.ofReal_re, cosAt_self, step_eq_one hβ1 le_rfl]
    exact one_pos
  · have hc : β < cosAt x₀ x := by
      by_contra hc
      exact hx (by rw [bump_apply, step_eq_zero hβ1 (not_lt.mp hc), Complex.ofReal_zero])
    rw [hgx, hh, bump_apply, step_eq_one hαβ hc.le, Complex.ofReal_one, mul_one,
      add_sub_cancel]

end Helpers

set_option linter.dupNamespace false in
/- **Wiener–Lévy theorem.** If `φ` is complex-analytic on a neighbourhood of
the range of a Wiener-algebra function `f`, then the composed function
`φ ∘ f` is again in the Wiener algebra. -/
/-- **Wiener–Lévy theorem.** Let $T > 0$, and let $f : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ be a
continuous function in the Wiener algebra. Let $U \subseteq \mathbb{C}$ be an open set containing
the range of $f$, and let $\varphi : \mathbb{C} \to \mathbb{C}$ be analytic at every point of $U$.
Then there is a continuous function $g : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ with
$g(x) = \varphi(f(x))$ for every $x$, and $g$ lies in the Wiener algebra.

Source: P. Lévy, Sur la convergence absolue des séries de Fourier, Compositio Math. 1 (1935), 1-14;
N. Wiener, Tauberian theorems, Ann. of Math. 33 (1932), 1-100. Listed as §226 in O. Knill, Some
Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §226. Via
leanprover/lean-eval@38361be, problem `wiener_levy_analytic_calculus`. -/
public theorem wiener_levy_analytic_calculus (f : C(AddCircle T, ℂ))
    (φ : ℂ → ℂ) (U : Set ℂ) (hf : InWienerAlgebra f)
    (hU : IsOpen U) (hrange : range f ⊆ U)
    (hφ : AnalyticOnNhd ℂ φ U) :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = φ (f x)) ∧ InWienerAlgebra g
    := by
  choose σ g hσ hg hσnn hσpos hσg using exists_local f hf hU hrange hφ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => {x | 0 < (σ i x).re})
    (fun i => isOpen_lt continuous_const (Complex.continuous_re.comp (σ i).continuous))
    (fun x _ => mem_iUnion.mpr ⟨x, hσpos x⟩)
  let S : C(AddCircle T, ℂ) := ∑ i ∈ t, σ i
  let P : C(AddCircle T, ℂ) := ∑ i ∈ t, σ i * g i
  have hS : InWienerAlgebra S := (wienerSubalgebra (T := T)).sum_mem fun i _ => hσ i
  have hP : InWienerAlgebra P := (wienerSubalgebra (T := T)).sum_mem fun i _ =>
    (wienerSubalgebra (T := T)).mul_mem (hσ i) (hg i)
  have hSx : ∀ x, S x = ∑ i ∈ t, σ i x := fun x => by simp [S]
  have hS0 : ∀ x, S x ≠ 0 := by
    intro x h0
    obtain ⟨i, hi, hix⟩ : ∃ i ∈ t, 0 < (σ i x).re := by
      simpa using ht (mem_univ x)
    have hpos : 0 < (S x).re := by
      rw [hSx, Complex.re_sum]
      exact Finset.sum_pos' (fun j _ => hσnn j x) ⟨i, hi, hix⟩
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨Si, hSi, hSimem⟩ := wiener_inverse_closed S hS hS0
  refine ⟨Si * P, fun x => ?_, (wienerSubalgebra (T := T)).mul_mem hSimem hP⟩
  have hPx : P x = S x * φ (f x) := by
    rw [hSx, Finset.sum_mul]
    simp only [P, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : σ i x = 0
    · simp [h0]
    · rw [hσg i x h0]
  rw [ContinuousMap.mul_apply, hSi, hPx, ← mul_assoc, inv_mul_cancel₀ (hS0 x), one_mul]

end

end Analysis.WienerLevy

end MathlibExt.Analysis.WienerLevyWanted
