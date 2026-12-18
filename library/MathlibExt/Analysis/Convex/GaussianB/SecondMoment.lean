/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import MathlibExt.MeasureTheory.Integral.PrekopaLeindler

/-!
# Second moments of log-concave weights restricted to symmetric convex sets

Let `S` be a compact, convex, origin-symmetric set in a finite-dimensional real inner product
space and let `q` be a convex even function. This file proves:

* `MathlibExt.ConvexGeometry.prekopa_leindler_of_innerProductSpace`: the Prékopa–Leindler
  inequality on a finite-dimensional real inner product space;
* `MathlibExt.ConvexGeometry.setIntegral_exp_neg_add_le`: translating the weight `exp (-q)` does
  not increase its integral over `S` (an Anderson-type inequality);
* `MathlibExt.ConvexGeometry.setIntegral_sq_mul_exp_neg_le`: if
  `q (w + t • z) = q w + t ℓ(w) + t² σ` for all `w` and `t`, then
  `∫_S ℓ² exp (-q) ≤ 2 σ ∫_S exp (-q)`. For a Gaussian weight this says that the restriction of a
  Gaussian measure to a symmetric convex set has covariance at most that of the Gaussian.

## References

* A. Prékopa, *On logarithmic concave measures and functions*, Acta Sci. Math. 34 (1973)
  (not read; unverified).
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and
  some probability inequalities*, Proc. Amer. Math. Soc. 6 (1955) (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

/-- For every real `u`, `2 + u² ≤ exp u + exp (-u)`, that is, `cosh u ≥ 1 + u² / 2`. -/
private theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) : 2 + u ^ 2 ≤ exp u + exp (-u) := by
  have hc : exp u + exp (-u) = 2 * cosh u := by rw [cosh_eq]; ring
  have h2 : cosh u = 1 + 2 * sinh (u / 2) ^ 2 := by
    have := cosh_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring, cosh_sq] at this
    linarith
  have h3 : (u / 2) ^ 2 ≤ sinh (u / 2) ^ 2 := by
    rcases le_total 0 (u / 2) with h | h
    · have := self_le_sinh_iff.2 h
      nlinarith
    · have := sinh_le_self_iff.2 h
      nlinarith
  rw [hc, h2]
  nlinarith

/-- For every real `x`, `exp x - 1 ≤ x * exp x`. -/
private theorem exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := add_one_le_exp (-x)
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos x]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Prékopa–Leindler inequality.** Let $E$ be a finite-dimensional real inner product space with
its standard Lebesgue measure (the unit cube of every orthonormal basis has volume $1$), let $0 < t
< 1$, and let $f, g, h : E \to [0, \infty]$ be measurable functions with $f(x)^{1 - t} g(y)^t \le
h((1 - t) x + t y)$ for all $x, y \in E$. Then $\bigl( \int_E f \bigr)^{1 - t} \bigl( \int_E g
\bigr)^t \le \int_E h$, where the integrals are Lebesgue integrals with values in $[0, \infty]$ and
$0 \cdot \infty = 0$. -/
theorem prekopa_leindler_of_innerProductSpace {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  set e := (stdOrthonormalBasis ℝ E).repr
  have hp : MeasurePreserving e.symm := e.symm.measurePreserving
  have he : Measurable e.symm := e.symm.continuous.measurable
  rw [← hp.lintegral_comp hf, ← hp.lintegral_comp hg, ← hp.lintegral_comp hh]
  refine MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht0 ht1
    (hf.comp he) (hg.comp he) (hh.comp he) fun x y => ?_
  have := hfgh (e.symm x) (e.symm y)
  change ENNReal.rpow (f (e.symm x)) (1 - t) * ENNReal.rpow (g (e.symm y)) t ≤
    h (e.symm ((1 - t) • x + t • y))
  rw [map_add, map_smul, map_smul]
  exact this

/-- **An Anderson-type inequality.** Let $E$ be a finite-dimensional real inner product space with
its standard Lebesgue measure (the unit cube of every orthonormal basis has volume $1$), let $S
\subseteq E$ be compact, convex and symmetric about the origin ($-x \in S$ whenever $x \in S$), and
let $q : E \to \mathbb{R}$ be continuous, convex and even ($q(-x) = q(x)$ for all $x$). Then for
every $z \in E$, $\int_S e^{-q(x + z)} \, dx \le \int_S e^{-q(x)} \, dx$. -/
theorem setIntegral_exp_neg_add_le {S : Set E} (hS : Convex ℝ S) (hSc : IsCompact S)
    (hsymm : ∀ x ∈ S, -x ∈ S) {q : E → ℝ} (hq : ConvexOn ℝ univ q) (hqc : Continuous q)
    (heven : ∀ x, q (-x) = q x) (z : E) :
    ∫ x in S, exp (-q (x + z)) ≤ ∫ x in S, exp (-q x) := by
  have hSm : MeasurableSet S := hSc.measurableSet
  set F : E → ℝ≥0∞ := S.indicator fun x => ENNReal.ofReal (exp (-q (x + z))) with hF_def
  set G : E → ℝ≥0∞ := S.indicator fun x => ENNReal.ofReal (exp (-q (x - z))) with hG_def
  set H : E → ℝ≥0∞ := S.indicator fun x => ENNReal.ofReal (exp (-q x)) with hH_def
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).indicator hSm
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).indicator hSm
  have hHm : Measurable H :=
    (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).indicator hSm
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hPL := prekopa_leindler_of_innerProductSpace (t := 1 / 2) (by norm_num) (by norm_num)
    hFm hGm hHm (fun x y => by
      rw [h12]
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
            hS hx hy (by norm_num) (by norm_num) (by norm_num)
          rw [hF_def, hG_def, hH_def, indicator_of_mem hx, indicator_of_mem hy,
            indicator_of_mem hm,
            ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← exp_mul, ← exp_mul, ← exp_add, exp_le_exp]
          have hc := hq.2 (mem_univ (x + z)) (mem_univ (y - z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have hmid : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (y - z) =
              (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by module
          rw [hmid, smul_eq_mul, smul_eq_mul] at hc
          linarith
        · rw [hG_def, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
          exact zero_le
      · rw [hF_def, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
        exact zero_le)
  have hGF : ∫⁻ x, G x = ∫⁻ x, F x := by
    have hGeq : G = fun x => F (-x) := by
      ext x
      by_cases hx : x ∈ S
      · rw [hG_def, hF_def, indicator_of_mem hx, indicator_of_mem (hsymm x hx),
          show -x + z = -(x - z) by abel, heven]
      · have hnx : -x ∉ S := fun h => hx (by simpa using hsymm _ h)
        rw [hG_def, hF_def, indicator_of_notMem hx, indicator_of_notMem hnx]
    rw [hGeq, (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp hFm]
  rw [hGF, h12, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one] at hPL
  have hIF : IntegrableOn (fun x => exp (-q (x + z))) S :=
    (ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop)))
  have hIH : IntegrableOn (fun x => exp (-q x)) S :=
    (ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop)))
  have eF : ENNReal.ofReal (∫ x in S, exp (-q (x + z))) = ∫⁻ x, F x := by
    rw [ofReal_integral_eq_lintegral_ofReal hIF (ae_of_all _ fun x => (exp_pos _).le), hF_def,
      lintegral_indicator hSm]
  have eH : ENNReal.ofReal (∫ x in S, exp (-q x)) = ∫⁻ x, H x := by
    rw [ofReal_integral_eq_lintegral_ofReal hIH (ae_of_all _ fun x => (exp_pos _).le), hH_def,
      lintegral_indicator hSm]
  rw [← eF, ← eH] at hPL
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg hSm fun x _ => (exp_pos _).le)).1 hPL

/-- **Second-moment bound for log-concave weights on symmetric convex sets.** Let $E$ be a
finite-dimensional real inner product space with its standard Lebesgue measure (the unit cube of
every orthonormal basis has volume $1$), let $S \subseteq E$ be compact, convex and symmetric about
the origin, and let $q : E \to \mathbb{R}$ be continuous, convex and even. Let $\ell : E \to
\mathbb{R}$ be continuous, $z \in E$ and $\sigma \in \mathbb{R}$, and assume $q(w + t z) = q(w) + t
\, \ell(w) + t^2 \sigma$ for all $w \in E$ and $t \in \mathbb{R}$. Then $\int_S \ell(w)^2 e^{-q(w)}
\, dw \le 2 \sigma \int_S e^{-q(w)} \, dw$. -/
theorem setIntegral_sq_mul_exp_neg_le {S : Set E} (hS : Convex ℝ S) (hSc : IsCompact S)
    (hsymm : ∀ x ∈ S, -x ∈ S) {q ℓ : E → ℝ} (hq : ConvexOn ℝ univ q) (hqc : Continuous q)
    (heven : ∀ x, q (-x) = q x) (hℓ : Continuous ℓ) {z : E} {σ : ℝ}
    (hz : ∀ (w : E) (t : ℝ), q (w + t • z) = q w + t * ℓ w + t ^ 2 * σ) :
    ∫ w in S, ℓ w ^ 2 * exp (-q w) ≤ 2 * σ * ∫ w in S, exp (-q w) := by
  have hSm : MeasurableSet S := hSc.measurableSet
  set Z := ∫ w in S, exp (-q w) with hZ_def
  set M := ∫ w in S, ℓ w ^ 2 * exp (-q w) with hM_def
  have hZ : 0 ≤ Z := setIntegral_nonneg hSm fun _ _ => (exp_pos _).le
  have key : ∀ t : ℝ, t ≠ 0 → M ≤ 2 * σ * Z * exp (t ^ 2 * σ) := by
    intro t ht
    have h1 := setIntegral_exp_neg_add_le hS hSc hsymm hq hqc heven (t • z)
    have h2 := setIntegral_exp_neg_add_le hS hSc hsymm hq hqc heven ((-t) • z)
    have hpt : ∀ w, exp (-(t ^ 2 * σ)) * 2 * exp (-q w) +
        exp (-(t ^ 2 * σ)) * t ^ 2 * (ℓ w ^ 2 * exp (-q w)) ≤
        exp (-q (w + t • z)) + exp (-q (w + (-t) • z)) := by
      intro w
      rw [hz, hz]
      have hc := two_add_sq_le_exp_add_exp_neg (t * ℓ w)
      have e1 : exp (-(q w + t * ℓ w + t ^ 2 * σ)) =
          exp (-(t ^ 2 * σ)) * exp (-q w) * exp (-(t * ℓ w)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have e2 : exp (-(q w + -t * ℓ w + (-t) ^ 2 * σ)) =
          exp (-(t ^ 2 * σ)) * exp (-q w) * exp (t * ℓ w) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [e1, e2]
      have hp : 0 ≤ exp (-(t ^ 2 * σ)) * exp (-q w) := by positivity
      calc exp (-(t ^ 2 * σ)) * 2 * exp (-q w) +
            exp (-(t ^ 2 * σ)) * t ^ 2 * (ℓ w ^ 2 * exp (-q w))
          = (exp (-(t ^ 2 * σ)) * exp (-q w)) * (2 + (t * ℓ w) ^ 2) := by ring
        _ ≤ (exp (-(t ^ 2 * σ)) * exp (-q w)) * (exp (t * ℓ w) + exp (-(t * ℓ w))) :=
          mul_le_mul_of_nonneg_left hc hp
        _ = _ := by ring
    have hI0 : IntegrableOn (fun w => exp (-q w)) S :=
      ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop))
    have hI1 : IntegrableOn (fun w => ℓ w ^ 2 * exp (-q w)) S :=
      ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop))
    have hIa : IntegrableOn (fun w => exp (-q (w + t • z))) S :=
      ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop))
    have hIb : IntegrableOn (fun w => exp (-q (w + (-t) • z))) S :=
      ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop))
    have hint := setIntegral_mono_on (μ := volume)
      (f := fun w => exp (-(t ^ 2 * σ)) * 2 * exp (-q w) +
        exp (-(t ^ 2 * σ)) * t ^ 2 * (ℓ w ^ 2 * exp (-q w)))
      (g := fun w => exp (-q (w + t • z)) + exp (-q (w + (-t) • z)))
      (ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop)))
      (ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn (by fun_prop))) hSm
      (fun w _ => hpt w)
    rw [integral_add (hI0.const_mul _) (hI1.const_mul _), integral_add hIa hIb,
      integral_const_mul, integral_const_mul] at hint
    have hA : exp (-(t ^ 2 * σ)) * (2 * Z + t ^ 2 * M) ≤ 2 * Z := by
      rw [← hZ_def, ← hM_def] at hint
      nlinarith
    have hB := mul_le_mul_of_nonneg_left hA (exp_pos (t ^ 2 * σ)).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at hB
    have hC := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp (t ^ 2 * σ))
      (by positivity : (0 : ℝ) ≤ 2 * Z)
    have h3 : t ^ 2 * M ≤ t ^ 2 * (2 * σ * Z * exp (t ^ 2 * σ)) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hlim : Tendsto (fun k : ℕ => 2 * σ * Z * exp ((1 / ((k : ℝ) + 1)) ^ 2 * σ)) atTop
      (𝓝 (2 * σ * Z * exp ((0 : ℝ) ^ 2 * σ))) :=
    ((Continuous.tendsto (f := fun t : ℝ => 2 * σ * Z * exp (t ^ 2 * σ)) (by fun_prop) 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have := ge_of_tendsto' hlim (fun k => key _ (by positivity))
  simpa using this

end MathlibExt.ConvexGeometry
