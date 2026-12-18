/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# Finite-time blow-up of excitatory NNLIF networks

`WantedExt.Biology.NNLIFBlowUpWanted.IsAdmissibleTest` defines the bounded smooth test
functions. `WantedExt.Biology.NNLIFBlowUpWanted.weakIntegrand` is the weak PDE integrand,
and `WantedExt.Biology.NNLIFBlowUpWanted.IsGlobalWeakSolution` records its solution conditions.

The private lemmas `WantedExt.Biology.NNLIFBlowUpWanted.admissible_one` and
`WantedExt.Biology.NNLIFBlowUpWanted.mass_eq` give mass conservation.
`WantedExt.Biology.NNLIFBlowUpWanted.admissible_exp` verifies the exponential test, and
`WantedExt.Biology.NNLIFBlowUpWanted.integral_nonneg_of_lower_bound` compares its moment
using an absolutely continuous integrating factor. The moment grows at least linearly,
contradicting the upper bound from unit mass.

## Main results

`WantedExt.Biology.NNLIFBlowUpWanted.not_exists_globalWeakSolution` states finite-time
blow-up under the drift, diffusion and initial exponential-moment hypotheses.

## References

M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy
Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience
1 (2011), 7, Definition 2.1 and Theorem 2.2, https://doi.org/10.1186/2190-8567-1-7;
preprint arXiv:1010.4683, https://doi.org/10.48550/arXiv.1010.4683.
-/

@[expose] public section

namespace WantedExt.Biology.NNLIFBlowUpWanted

open MeasureTheory
open scoped ContDiff Topology

/-- Smooth tests on the closed voltage-time domain, with uniformly bounded values, time
derivative, second voltage derivative and voltage times the first voltage derivative on its
interior. This bounded-test convention makes the time and endpoint pairings in Definition 2.1
of Cáceres–Carrillo–Perthame finite for `L¹` densities without extra tail moments. That
definition takes the tests `φ ∈ C^∞((-∞, V_F] × [0, T])` with `∂²φ/∂v²` and `v ∂φ/∂v` bounded;
this class also bounds the values and the time derivative. -/
def IsAdmissibleTest (V_F T : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (Set.Iic V_F ×ˢ Set.Icc 0 T) ∧
    ∃ C : ℝ, ∀ v ∈ Set.Iio V_F, ∀ t ∈ Set.Ioo 0 T,
      |φ (v, t)| ≤ C ∧
        |deriv (fun s => φ (v, s)) t| ≤ C ∧
        |iteratedDeriv 2 (fun w => φ (w, t)) v| ≤ C ∧
        |v * deriv (fun w => φ (w, t)) v| ≤ C

/-- The integrand `p(v,t) [-∂ₜφ - h(v, N(t)) ∂ᵥφ - a(N(t)) ∂ᵥ²φ]` of the NNLIF weak formulation,
Cáceres–Carrillo–Perthame, Definition 2.1, eq. (2.1). -/
noncomputable def weakIntegrand (h : ℝ → ℝ → ℝ) (a : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  p x.2 x.1 * (-deriv (fun s => φ (x.1, s)) x.2 -
    h x.1 (N x.2) * deriv (fun w => φ (w, x.2)) x.1 -
    a (N x.2) * iteratedDeriv 2 (fun w => φ (w, x.2)) x.1)

/-- A global NNLIF weak solution in the sense of Cáceres–Carrillo–Perthame, Definition 2.1,
tested against the bounded admissible tests. Definition 2.1 itself is stated for
`h(v,N) = -v + bN` and `a(N) = a₀ + a₁N`, with tests `φ ∈ C^∞((-∞, V_F] × [0, T])` such that
`∂²φ/∂v²` and `v ∂φ/∂v` are bounded; this notion tests against fewer functions (values and time
derivatives bounded too) and allows general `h` and `a`. The density has an
`L∞([0,∞); L¹(-∞,V_F))` representative, is nonnegative, and the firing rate is nonnegative and
locally integrable up to time zero. The finite pairings make (2.1) meaningful for the general
coefficients of Theorem 2.2. Its reset-minus-threshold term encodes reinjection, the absorbing
boundary and the outgoing flux weakly; the initial datum is imposed by the initial pairing,
without classical boundary traces of an `L¹` density. -/
structure IsGlobalWeakSolution (V_R V_F : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) : Prop where
  density_nonneg : ∀ t ∈ Set.Ici (0 : ℝ),
    ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p t v
  density_space : ∃ q : ℝ → Lp ℝ 1 (volume.restrict (Set.Iio V_F)),
    MemLp q ⊤ (volume.restrict (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), p t =ᵐ[volume.restrict (Set.Iio V_F)] q t
  firing_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 ≤ N t
  firing_locallyIntegrable : LocallyIntegrableOn N (Set.Ici 0)
  weak_formulation : ∀ T : ℝ, 0 < T → ∀ φ : ℝ × ℝ → ℝ,
    IsAdmissibleTest V_F T φ →
      IntegrableOn (weakIntegrand h a p N φ) (Set.Iio V_F ×ˢ Set.Ioo 0 T) ∧
      IntegrableOn (fun v => p₀ v * φ (v, 0)) (Set.Iio V_F) ∧
      IntegrableOn (fun v => p T v * φ (v, T)) (Set.Iio V_F) ∧
      IntegrableOn (fun t => N t * (φ (V_R, t) - φ (V_F, t))) (Set.Ioo 0 T) ∧
      (∫ t in Set.Ioo 0 T, ∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)) =
        (∫ t in Set.Ioo 0 T, N t * (φ (V_R, t) - φ (V_F, t))) +
          (∫ v in Set.Iio V_F, p₀ v * φ (v, 0)) -
          (∫ v in Set.Iio V_F, p T v * φ (v, T))

private lemma admissible_one (V_F T : ℝ) :
    IsAdmissibleTest V_F T (fun _ => 1) := by
  refine ⟨contDiff_const.contDiffOn, 1, ?_⟩
  intro v _ t _
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma mass_eq (V_R V_F : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (hs : IsGlobalWeakSolution V_R V_F h a p₀ p N)
    (T : ℝ) (hT : 0 < T) :
    (∫ v in Set.Iio V_F, p T v) = ∫ v in Set.Iio V_F, p₀ v := by
  have hw := (hs.weak_formulation T hT (fun _ => 1) (admissible_one V_F T)).2.2.2.2
  simp [weakIntegrand, iteratedDeriv_succ, iteratedDeriv_zero] at hw
  linarith

private lemma admissible_exp (V_F T μ : ℝ) (hμ : 0 < μ) :
    IsAdmissibleTest V_F T (fun x => Real.exp (μ * x.1)) := by
  let E := Real.exp (μ * V_F)
  let C := (1 + μ ^ 2 + μ * |V_F|) * E + Real.exp (-1)
  refine ⟨(contDiff_const.mul contDiff_fst).exp.contDiffOn, C, ?_⟩
  intro v hv t _
  have he : Real.exp (μ * v) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.le hμ.le)
  have hE : 0 < E := Real.exp_pos _
  have hvb : |v * (μ * Real.exp (μ * v))| ≤
      μ * |V_F| * E + Real.exp (-1) := by
    by_cases hv0 : v < 0
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv0.le (by positivity))]
      have hh := Real.mul_exp_neg_le_exp_neg_one (-μ * v)
      have hh' : -(v * (μ * Real.exp (μ * v))) ≤ Real.exp (-1) := by
        have harg : -(-μ * v) = μ * v := by ring
        rw [harg] at hh
        nlinarith [hh]
      exact hh'.trans (le_add_of_nonneg_left (by positivity))
    · have hv0 : 0 ≤ v := le_of_not_gt hv0
      rw [abs_of_nonneg (by positivity)]
      have hle : v * μ ≤ μ * |V_F| := by
        nlinarith [hv.le.trans (le_abs_self V_F)]
      have hh : v * μ * Real.exp (μ * v) ≤ μ * |V_F| * E :=
        mul_le_mul hle he (Real.exp_pos _).le (by positivity)
      nlinarith [Real.exp_pos (-1)]
  simp only [deriv_const, ← iteratedDeriv_one, iteratedDeriv_exp_const_mul, pow_one, abs_zero,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ μ ^ 2 * Real.exp (μ * v))]
  dsimp [C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg μ, mul_nonneg hμ.le (abs_nonneg V_F), Real.exp_pos (-1)]
  · positivity
  · have hh := mul_le_mul_of_nonneg_left he (sq_nonneg μ)
    nlinarith [mul_nonneg hμ.le (abs_nonneg V_F), Real.exp_pos (-1)]
  · have hh : 0 ≤ (1 + μ ^ 2) * E := by positivity
    linarith

private lemma integral_nonneg_of_lower_bound (T u₀ : ℝ) (hT : 0 ≤ T)
    (A g : ℝ → ℝ) (hA : IntervalIntegrable A volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) (hu₀ : 0 ≤ u₀)
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      A t * (u₀ + ∫ s in (0 : ℝ)..t, g s) ≤ g t) :
    0 ≤ u₀ + ∫ s in (0 : ℝ)..T, g s := by
  let U := fun t => u₀ + ∫ s in (0 : ℝ)..t, g s
  let F := fun t => -(∫ s in (0 : ℝ)..t, A s)
  have hzero : (0 : ℝ) ∈ Set.uIcc 0 T := Set.left_mem_uIcc
  have hU : AbsolutelyContinuousOnInterval U 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => u₀)).contDiffOn.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    (hA.absolutelyContinuousOnInterval_intervalIntegral hzero).neg
  obtain ⟨C, hC⟩ := hF.exists_bound
  have hm : Set.MapsTo F (Set.uIcc 0 T) (Set.Icc (-C) C) := by
    intro t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC t ht)
  obtain ⟨K, hK⟩ :=
    (Real.contDiff_exp : ContDiff ℝ 1 Real.exp).contDiffOn.exists_lipschitzOnWith
      (by norm_num) (convex_Icc (-C) C) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval (fun t => Real.exp (F t)) 0 T :=
    hK.comp_absolutelyContinuousOnInterval hm hF
  have hW : AbsolutelyContinuousOnInterval (fun t => Real.exp (F t) * U t) 0 T :=
    hE.mul hU
  have hd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt (fun t => Real.exp (F t) * U t)
        (Real.exp (F t) * (g t - A t * U t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hA.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with t htA htg
    intro ht
    have htu : t ∈ Set.uIcc 0 T := Set.Icc_subset_uIcc ht
    have hdF : HasDerivAt F (-A t) t := (htA htu 0 hzero).neg
    have hdU : HasDerivAt U (g t) t := (htg htu 0 hzero).const_add u₀
    convert hdF.exp.mul hdU using 1
    ring
  have hw : 0 ≤ ∫ t in (0 : ℝ)..T, deriv (fun t => Real.exp (F t) * U t) t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hT
    filter_upwards [hd, hineq] with t ht hi
    rw [ht.deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hi)
  rw [hW.integral_deriv_eq_sub] at hw
  have hWzero : Real.exp (F 0) * U 0 = u₀ := by simp [F, U]
  rw [hWzero] at hw
  have hprod : 0 ≤ Real.exp (F T) * U T := by linarith
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hprod

/-- **Finite-time blow-up for average-excitatory NNLIF networks.** For reset `V_R < V_F`, positive
connectivity `b` and a positive diffusion lower bound `a_m > 0`, assume `h(v,n) + v ≥ b n` for
`v ≤ V_F`, `n ≥ 0`, and `a(n) ≥ a_m` for `n ≥ 0`. If `μ > max (V_F / a_m) (1 / b)` and the initial
probability density has exponential moment at least `(exp (μ V_F) - exp (μ V_R)) / (b μ)`, there is
no global-in-time weak solution. This explicit, non-strict concentration threshold is the one in the
source's proof. Nonnegativity, integrability and unit mass of the initial datum are the model's
standing assumptions. The weak formulation uses smooth tests with bounded values and time
derivatives, as well as the source's voltage-derivative bounds; this convention ensures finite time
and endpoint pairings without imposing extra tail moments and retains the exponential multiplier.
The weak solutions considered carry finite weak pairings for general coefficients.

Source: M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy
Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience
1 (2011), 7, Definition 2.1 and Theorem 2.2, https://doi.org/10.1186/2190-8567-1-7;
preprint arXiv:1010.4683, https://doi.org/10.48550/arXiv.1010.4683. -/
public theorem not_exists_globalWeakSolution
    (V_R V_F b a_m μ : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (hreset : V_R < V_F) (hb : 0 < b) (ha_m : 0 < a_m)
    (hdrift : ∀ v ∈ Set.Iic V_F, ∀ n : ℝ, 0 ≤ n → b * n ≤ h v n + v)
    (hdiffusion : ∀ n : ℝ, 0 ≤ n → a_m ≤ a n)
    (hμ : max (V_F / a_m) (1 / b) < μ)
    (hp₀_nonneg : ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p₀ v)
    (hp₀_integrable : IntegrableOn p₀ (Set.Iio V_F))
    (hp₀_mass : ∫ v in Set.Iio V_F, p₀ v = 1)
    (hconcentrated : (Real.exp (μ * V_F) - Real.exp (μ * V_R)) / (b * μ) ≤
      ∫ v in Set.Iio V_F, Real.exp (μ * v) * p₀ v) :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ), IsGlobalWeakSolution V_R V_F h a p₀ p N
 := by
  rintro ⟨p, N, hs⟩
  have hμ₀ : 0 < μ := lt_trans (one_div_pos.mpr hb)
    ((le_max_right (V_F / a_m) (1 / b)).trans_lt hμ)
  let E := fun v => Real.exp (μ * v)
  let φ := fun x : ℝ × ℝ => E x.1
  let y := fun t => ∫ v in Set.Iio V_F, p t v * E v
  let y₀ := ∫ v in Set.Iio V_F, p₀ v * E v
  let D := E V_F - E V_R
  let α := μ * (a_m * μ - V_F)
  let β := b * μ
  let G := fun t => -(∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)) - D * N t
  have hφ (T : ℝ) : IsAdmissibleTest V_F T φ := admissible_exp V_F T μ hμ₀
  have hN (T : ℝ) : IntegrableOn N (Set.Icc 0 T) :=
    (hs.firing_locallyIntegrable.mono_set (Set.Icc_subset_Ici_self)).integrableOn_isCompact
      isCompact_Icc
  have hNnonneg (T : ℝ) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), 0 ≤ N t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hn := (ae_restrict_iff' measurableSet_Ici).mp hs.firing_nonneg
    filter_upwards [hn] with t ht
    exact fun hmem => ht hmem.1.le
  have hraw (T : ℝ) (hT : 0 < T) :
      Integrable (weakIntegrand h a p N φ)
        ((volume.restrict (Set.Iio V_F)).prod (volume.restrict (Set.Ioo 0 T))) := by
    rw [Measure.prod_restrict]
    exact (hs.weak_formulation T hT φ (hφ T)).1
  have hG (T : ℝ) (hT : 0 < T) : IntegrableOn G (Set.Ioo 0 T) :=
    (hraw T hT).integral_prod_right.neg.sub
      ((hN T).mono_set Set.Ioo_subset_Icc_self |>.const_mul D)
  have hy (T : ℝ) (hT : 0 < T) : y T = y₀ + ∫ t in Set.Ioo 0 T, G t := by
    have hw := (hs.weak_formulation T hT φ (hφ T)).2.2.2.2
    have hi := (hraw T hT).integral_prod_right
    have hn := ((hN T).mono_set Set.Ioo_subset_Icc_self).const_mul D
    dsimp [G]
    rw [integral_sub (f := fun t => -(∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)))
      hi.neg hn, integral_neg, integral_const_mul]
    have hh : (∫ t in Set.Ioo 0 T, N t * (φ (V_R, t) - φ (V_F, t))) =
        -D * ∫ t in Set.Ioo 0 T, N t := by
      simp only [φ, D]
      rw [integral_mul_const]
      ring
    rw [hh] at hw
    dsimp [y, y₀]
    linarith
  have hβ : 0 < β := mul_pos hb hμ₀
  have hα : 0 < α := by
    have hh := (div_lt_iff₀ ha_m).mp
      ((le_max_left (V_F / a_m) (1 / b)).trans_lt hμ)
    exact mul_pos hμ₀ (sub_pos.mpr (by nlinarith))
  have hEbound : ∀ᵐ v ∂volume.restrict (Set.Iio V_F), ‖E v‖ ≤ E V_F := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with v hv
    simpa [E, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.le hμ₀.le)
  have hi₀ : IntegrableOn (fun v => p₀ v * E v) (Set.Iio V_F) :=
    hp₀_integrable.mul_bdd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      hEbound
  have hn₀ : 0 ≤ᵐ[volume.restrict (Set.Iio V_F)] (fun v => p₀ v * E v) := by
    filter_upwards [hp₀_nonneg] with v hv
    exact mul_nonneg hv (Real.exp_pos _).le
  have hy₀ : 0 < y₀ := by
    by_contra hh
    have hz : y₀ = 0 := le_antisymm (le_of_not_gt hh) (integral_nonneg_of_ae hn₀)
    have heq := (integral_eq_zero_iff_of_nonneg_ae hn₀ hi₀).mp hz
    have hpzero : p₀ =ᵐ[volume.restrict (Set.Iio V_F)] 0 := by
      filter_upwards [heq] with v hv
      exact (mul_eq_zero.mp hv).resolve_right (Real.exp_ne_zero _)
    have hmzero : (∫ v in Set.Iio V_F, p₀ v) = 0 := by
      rw [integral_congr_ae hpzero]
      simp
    linarith
  have hC : D ≤ β * y₀ := by
    have hh : D / β ≤ y₀ := by
      dsimp [D, β, E, y₀]
      simpa only [mul_comm] using hconcentrated
    nlinarith [(div_le_iff₀ hβ).mp hh]
  have hybound (t : ℝ) (ht : 0 < t) : y t ≤ E V_F := by
    have hip := (hs.weak_formulation t ht (fun _ => 1) (admissible_one V_F t)).2.2.1
    simp only [mul_one] at hip
    have hiy := (hs.weak_formulation t ht φ (hφ t)).2.2.1
    have hh : y t ≤ (∫ v in Set.Iio V_F, p t v) * E V_F := by
      rw [← integral_mul_const]
      exact integral_mono_ae hiy (hip.mul_const _) (by
        filter_upwards [hs.density_nonneg t ht.le, hEbound] with v hv he
        exact mul_le_mul_of_nonneg_left ((le_abs_self (E v)).trans he) hv)
    rw [mass_eq V_R V_F h a p₀ p N hs t ht, hp₀_mass, one_mul] at hh
    exact hh
  have hineq (T : ℝ) (hT : 0 < T) :
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        (α + β * N t) * y t - D * N t ≤ G t := by
    filter_upwards [hNnonneg T, (hraw T hT).prod_left_ae,
      ae_restrict_mem measurableSet_Ioo] with t hn' hi' ht
    have hiy := (hs.weak_formulation t ht.1 φ (hφ t)).2.2.1
    have hh : (α + β * N t) * y t ≤
        -(∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)) := by
      rw [← integral_const_mul, ← integral_neg]
      apply integral_mono_ae (hiy.const_mul _) hi'.neg
      filter_upwards [hs.density_nonneg t ht.1.le,
        ae_restrict_mem measurableSet_Iio] with v hp hv
      have hc : α + β * N t ≤ μ * h v (N t) + a (N t) * μ ^ 2 := by
        have hd := mul_le_mul_of_nonneg_left (hdrift v hv.le (N t) hn') hμ₀.le
        have ha := mul_le_mul_of_nonneg_right (hdiffusion (N t) hn') (sq_nonneg μ)
        have hv' := mul_le_mul_of_nonneg_left hv.le hμ₀.le
        dsimp [α, β]
        nlinarith
      calc
        (α + β * N t) * (p t v * E v) ≤
            (μ * h v (N t) + a (N t) * μ ^ 2) * (p t v * E v) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hp (Real.exp_pos _).le)
        _ = -weakIntegrand h a p N φ (v, t) := by
          dsimp [weakIntegrand, φ, E]
          simp only [deriv_const, ← iteratedDeriv_one, iteratedDeriv_exp_const_mul, pow_one]
          ring
    exact sub_le_sub_right hh _
  have hymin (T : ℝ) (hT : 0 < T) : y₀ ≤ y T := by
    have hg : IntervalIntegrable G volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hG T hT)
    have hn : IntervalIntegrable N volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        ((hN T).mono_set Set.Ioo_subset_Icc_self)
    have ha : IntervalIntegrable (fun t => α + β * N t) volume 0 T :=
      intervalIntegrable_const.add (hn.const_mul β)
    have heq : volume.restrict (Set.Icc 0 T) = volume.restrict (Set.Ioo 0 T) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hi : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        (α + β * N t) * (0 + ∫ s in (0 : ℝ)..t, G s) ≤ G t := by
      rw [heq]
      filter_upwards [hineq T hT, hNnonneg T, ae_restrict_mem measurableSet_Ioo]
        with t ht hn htmem
      have hyt := hy t htmem.1
      rw [intervalIntegral.integral_of_le htmem.1.le, integral_Ioc_eq_integral_Ioo]
      have hc : 0 ≤ α * y₀ + N t * (β * y₀ - D) :=
        add_nonneg (mul_nonneg hα.le hy₀.le) (mul_nonneg hn (sub_nonneg.mpr hC))
      rw [hyt] at ht
      nlinarith only [ht, hc]
    have hh := integral_nonneg_of_lower_bound T 0 hT.le (fun t => α + β * N t) G ha hg
      (le_refl 0) hi
    rw [zero_add, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hh
    rw [hy T hT]
    linarith
  have hlower (T : ℝ) (hT : 0 < T) :
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), α * y₀ ≤ G t := by
    filter_upwards [hineq T hT, hNnonneg T, ae_restrict_mem measurableSet_Ioo]
      with t ht hn htmem
    have hm := hymin t htmem.1
    have hc : 0 ≤ N t * (β * y₀ - D) := mul_nonneg hn (sub_nonneg.mpr hC)
    have ha := mul_le_mul_of_nonneg_left hm hα.le
    have hb' := mul_le_mul_of_nonneg_left hm (mul_nonneg hβ.le hn)
    nlinarith
  have hgrowth (T : ℝ) (hT : 0 < T) : y₀ + α * y₀ * T ≤ y T := by
    have hi : IntegrableOn (fun _ : ℝ => α * y₀) (Set.Ioo 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp intervalIntegrable_const
    have hh := integral_mono_ae hi (hG T hT) (hlower T hT)
    have hc : (∫ _ in Set.Ioo 0 T, α * y₀) = α * y₀ * T := by
      simp [integral_const, hT.le, mul_comm]
    rw [hc] at hh
    rw [hy T hT]
    linarith
  have hD : 0 < D :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hreset hμ₀))
  let T := (E V_F + D) / (α * y₀)
  have hT : 0 < T := div_pos (by positivity) (mul_pos hα hy₀)
  have hh := hgrowth T hT
  have hbound := hybound T hT
  have hcancel : α * y₀ * T = E V_F + D := by
    dsimp [T]
    rw [mul_div_cancel₀ _ (mul_pos hα hy₀).ne']
  rw [hcancel] at hh
  linarith

end WantedExt.Biology.NNLIFBlowUpWanted
