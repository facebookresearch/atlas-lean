/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.EntireExponentialIntegral
import MathlibExt.Probability.Process.ImmigrationDeath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.Analysis.SpecialFunctions.ExponentialIntegral.Ei
public import MathlibExt.Probability.Distributions.NegativeBinomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Occupation measure of the transient birth–death process

The time-averaged Poisson law of constitutive transcription and its generating
function in terms of the exponential integral.
-/

@[expose] public section

namespace WantedExt.Biology.TransientBirthDeathOccupationWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Mean molecule count at process time `t` for transcription rate `α` and efflux
rate `β`, starting from mean `y₀`: `y(t) = (y₀ - α/β) * exp(-β*t) + α/β`.
The source uses it for `α, β > 0`, `y₀ ≥ 0` and `t ≥ 0`. -/
noncomputable def meanTraj (α β y₀ t : ℝ) : ℝ :=
  (y₀ - α / β) * Real.exp (-β * t) + α / β

/-- Transient law: the Poisson mass at count `x` with mean `meanTraj α β y₀ t`,
via Mathlib's `ProbabilityTheory.poissonMeasure`. The source uses it for `t ≥ 0` under its
parameters; `Real.toNNReal` clamps a negative mean to `0` (point mass at `0`). -/
noncomputable def transientPMF (α β y₀ t : ℝ) (x : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure (Real.toNNReal (meanTraj α β y₀ t))).real {x}

/-- Transient probability generating function `G(z; t) = exp((z - 1) * y(t))`. -/
noncomputable def transientPGF (α β y₀ z t : ℝ) : ℝ :=
  Real.exp ((z - 1) * meanTraj α β y₀ t)

/-- Occupation generating function for the uniform sampling law on `[0, T]`:
`H(z) = T⁻¹ ∫₀ᵀ G(z; t) dt`. -/
noncomputable def occupationPGF (α β y₀ T z : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, transientPGF α β y₀ z t ∂volume

/-- Occupation measure at count `x` for the uniform sampling law on `[0, T]`:
`P(x) = T⁻¹ ∫₀ᵀ P(x; t) dt`. -/
noncomputable def occupationPMF (α β y₀ T : ℝ) (x : ℕ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, transientPMF α β y₀ t x ∂volume

/-- General occupation measure at count `x` for a sampling law `μ` on process
times: `P_μ(x) = ∫ P(x; t) dμ(t)`. For probability `μ` supported on `t ≥ 0`
this is the `μ`-mixture of the transient Poisson laws; compare
`ProbabilityTheory.poissonMixtureReal`. -/
noncomputable def mixturePMF (α β y₀ : ℝ) (μ : Measure ℝ) (x : ℕ) : ℝ :=
  ∫ t, transientPMF α β y₀ t x ∂μ

/-- General occupation generating function for a sampling law `μ`:
`H_μ(z) = ∫ G(z; t) dμ(t)`. -/
noncomputable def mixturePGF (α β y₀ : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ t, transientPGF α β y₀ z t ∂μ


open Real Set

private noncomputable def weight (n : ℕ) (m : ℝ) := exp (-m) * m ^ n / n.factorial

private lemma mean_zero (a b y : ℝ) : meanTraj a b y 0 = y := by simp [meanTraj]

private lemma mean_deriv (a b y t : ℝ) (hb : b ≠ 0) :
    HasDerivAt (meanTraj a b y) (a - b * meanTraj a b y t) t := by
  have e := (((hasDerivAt_id t).const_mul (-b)).exp.const_mul (y - a / b)).add_const (a / b)
  apply e.congr_deriv
  simp only [id_eq, mul_one]; unfold meanTraj; field_simp; ring

private lemma mean_bounds {a b y t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ meanTraj a b y t ∧ meanTraj a b y t ≤ y + a / b := by
  let q := exp (-b * t)
  have h₀ : 0 ≤ q := (exp_pos _).le
  have h₁ : q ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht)
  have hab := div_nonneg ha hb.le
  change 0 ≤ (y - a / b) * q + a / b ∧ (y - a / b) * q + a / b ≤ _
  constructor <;> nlinarith [mul_nonneg hy h₀, mul_nonneg hab (sub_nonneg.mpr h₁),
    mul_nonneg hy (sub_nonneg.mpr h₁), mul_nonneg hab h₀]

private lemma mass_weight {a b y t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (n : ℕ) : transientPMF a b y t n = weight n (meanTraj a b y t) := by
  simp only [transientPMF, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mean_bounds ha hb hy ht).1, weight]

private lemma mass_cont (a b y : ℝ) (n : ℕ) : Continuous (fun t ↦ transientPMF a b y t n) := by
  simp only [transientPMF, poissonMeasure_real_singleton, meanTraj]; fun_prop

private lemma mass_bounds (a b y t : ℝ) (n : ℕ) :
    0 ≤ transientPMF a b y t n ∧ transientPMF a b y t n ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

-- Differentiate the factorial weights as polynomials times an exponential, without a
-- logarithmic derivative: an initially zero mean is included in the forward equations.
private lemma weight_deriv (n : ℕ) (m : ℝ) :
    HasDerivAt (weight n) (exp (-m) * (n * m ^ (n - 1) - m ^ n) / n.factorial) m := by
  apply (((hasDerivAt_id m).neg.exp.mul ((hasDerivAt_id m).pow n)).div_const _).congr_deriv
  simp only [id_eq, Pi.neg_apply, Pi.pow_apply]; ring

private lemma weight_flow (a b m : ℝ) (n : ℕ) :
    immigrationDeathFlow a b (fun j ↦ weight j m) n =
      exp (-m) * (n * m ^ (n - 1) - m ^ n) / n.factorial * (a - b * m) := by
  cases n with
  | zero => simp [immigrationDeathFlow, weight]; ring
  | succ n =>
    simp only [immigrationDeathFlow, weight, Nat.factorial_succ, Nat.add_sub_cancel, pow_succ]
    push_cast; field_simp; ring

private lemma mass_deriv {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun u ↦ transientPMF a b y u n)
      (immigrationDeathFlow a b (transientPMF a b y t) n) (Ici 0) t := by
  rw [show transientPMF a b y t = (fun j ↦ weight j (meanTraj a b y t)) from
    funext (mass_weight ha hb hy ht), weight_flow]
  exact ((weight_deriv n _).comp t (mean_deriv a b y t hb.ne')).hasDerivWithinAt.congr
    (fun s hs ↦ mass_weight ha hb hy hs n) (mass_weight ha hb hy ht n)

-- Bounded uniqueness also determines a solution with Poisson initial data. Subtract the
-- proposed Poisson curve and add the known deterministic-start solution. This gives a signed
-- bounded solution with exactly the initial condition required by the existing uniqueness law.
private lemma unique_mass {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (p : ℝ → ℕ → ℝ)
    (hp₀ : ∀ n, p 0 n = (poissonMeasure y.toNNReal).real {n})
    (hp : ∀ t, 0 ≤ t → ∀ n, 0 ≤ p t n) (hs : ∀ t, 0 ≤ t → HasSum (p t) 1)
    (hd : ∀ n t, 0 ≤ t → HasDerivWithinAt (fun u ↦ p u n) (immigrationDeathFlow a b (p t) n)
      (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : p t n = transientPMF a b y t n := by
  let B := immigrationDeathLaw a b 0
  let q (t : ℝ) (n : ℕ) := p t n - transientPMF a b y t n + B t n
  have Bf := isImmigrationDeathForward_immigrationDeathLaw hb.ne' a 0
  have qf : IsImmigrationDeathForward a b 0 q := by
    constructor
    · intro k
      simp only [q, hp₀, transientPMF, mean_zero, sub_self, zero_add]
      exact Bf.initial k
    · intro k s hpos
      have d := ((hd k s hpos).sub
        (mass_deriv ha hb hy k s hpos)).add (Bf.hasDerivWithinAt k s hpos)
      apply d.congr_deriv
      cases k <;> simp only [q, B, immigrationDeathFlow] <;> ring
  have bd (s : ℝ) (k : ℕ) (hpos : 0 ≤ s) : |q s k| ≤ 2 := by
    have hi := hs s hpos
    have p1 := (hi.summable.le_tsum k (fun j _ ↦ hp s hpos j)).trans_eq hi.tsum_eq
    have hB := hasSum_immigrationDeathLaw a b 0 s
    have bn (j : ℕ) : 0 ≤ B s j := immigrationDeathLaw_nonneg ha hb hpos 0 j
    have b1 : B s k ≤ 1 := (hB.summable.le_tsum k (fun j _ ↦ bn j)).trans_eq hB.tsum_eq
    have m := mass_bounds a b y s k
    rw [abs_le]; unfold q; constructor <;> linarith [hp s hpos k, bn k, m.1, m.2]
  have eq := congrFun (qf.eq_immigrationDeathLaw hb bd ht) n
  change p t n - transientPMF a b y t n + B t n = B t n at eq
  linarith

private lemma mass_pgf {a b y t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (z : ℝ) : HasSum (fun n ↦ transientPMF a b y t n * z ^ n) (transientPGF a b y z t) := by
  let m := meanTraj a b y t
  have h := (NormedSpace.expSeries_div_hasSum_exp (m * z)).mul_left (exp (-m))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext k; rw [mass_weight ha hb hy ht, weight, mul_pow]; dsimp only [m]; ring
  · unfold transientPGF m; congr 1; ring

private lemma mass_limit {a b y : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun t ↦ transientPMF a b y t n) atTop
      (𝓝 ((poissonMeasure (a / b).toNNReal).real {n})) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
  have m : Tendsto (meanTraj a b y) atTop (𝓝 (a / b)) := by
    change Tendsto (fun t ↦ meanTraj a b y t) _ _
    simpa only [Function.comp_def, neg_mul, id_eq, mul_zero, zero_add, meanTraj] using
      (h.const_mul (y - a / b)).add_const (a / b)
  have c : Continuous (fun r : ℝ ↦ (poissonMeasure r.toNNReal).real {n}) := by
    simp only [poissonMeasure_real_singleton]; fun_prop
  exact c.continuousAt.tendsto.comp m

-- The power series in the real Ei definition is -Ein(-x). The entire function is regular
-- at zero; only the logarithmic part requires treating nonzero arguments separately.
private lemma ei_eq (x : ℝ) : MetaMathlibExt.realExponentialIntegral x =
    Real.eulerMascheroniConstant + log x - (Complex.ein (-x : ℂ)).re := by
  have term (n : ℕ) : Complex.einTerm n (-(x : ℂ)) =
      -((x ^ (n + 1) / (((n : ℝ) + 1) * (n + 1).factorial) : ℝ) : ℂ) := by
    unfold Complex.einTerm; push_cast
    rw [pow_succ (-(x : ℂ)), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, pow_succ]
    ring
  simp only [MetaMathlibExt.realExponentialIntegral, Complex.ein, term, tsum_neg,
    ← Complex.ofReal_tsum, Complex.neg_re, Complex.ofReal_re, sub_neg_eq_add]

private lemma deriv_ei {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt MetaMathlibExt.realExponentialIntegral (exp x / x) x := by
  let j := deriv Complex.ein (-(x : ℂ))
  have eq := congrArg Complex.re (Complex.mul_deriv_ein (-(x : ℂ)))
  change ((-(x : ℂ)) * j).re = (1 - Complex.exp (-(-(x : ℂ)))).re at eq
  simp only [neg_neg, ← Complex.ofReal_exp, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    ← Complex.ofReal_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at eq
  have d := (Complex.differentiable_ein (↑(-x : ℝ))).hasDerivAt.real_of_complex.comp x
    (hasDerivAt_id x).neg
  rw [show MetaMathlibExt.realExponentialIntegral = (fun u : ℝ ↦ Real.eulerMascheroniConstant +
    log u - (Complex.ein (-(u : ℂ))).re) from funext ei_eq]
  have dd := ((Real.hasDerivAt_log hx).const_add Real.eulerMascheroniConstant).sub d
  convert dd using 1
  · funext u; simp [Function.comp_def, Pi.sub_apply]
  · change exp x / x = x⁻¹ - (deriv Complex.ein (↑(-x : ℝ))).re * (-1)
    rw [Complex.ofReal_neg]; change exp x / x = x⁻¹ - j.re * (-1)
    field_simp; linarith

private lemma uniform_ei {a b y T z : ℝ} (hb : 0 < b) (hT : 0 < T) :
    (((z - 1) * (y - a / b) ≠ 0) → occupationPGF a b y T z =
      exp ((z - 1) * (a / b)) / (b * T) *
        (MetaMathlibExt.realExponentialIntegral ((z - 1) * (y - a / b)) -
         MetaMathlibExt.realExponentialIntegral ((z - 1) * (y - a / b) * exp (-b * T)))) ∧
    (((z - 1) * (y - a / b) = 0) → occupationPGF a b y T z = exp ((z - 1) * (a / b))) := by
  let c := (z - 1) * (y - a / b); let p := exp ((z - 1) * (a / b))
  have eq (t : ℝ) : transientPGF a b y z t = p * exp (c * exp (-b * t)) := by
    unfold transientPGF meanTraj p c; rw [← exp_add]; congr 1; ring
  constructor
  · intro hc
    change c ≠ 0 at hc
    have deriv (t : ℝ) : HasDerivAt (fun s ↦ -(p / b) * MetaMathlibExt.realExponentialIntegral
        (c * exp (-b * s))) (transientPGF a b y z t) t := by
      have arg := (((hasDerivAt_id t).const_mul (-b)).exp.const_mul c)
      have dj := ((deriv_ei (mul_ne_zero hc (exp_pos _).ne')).comp t arg).const_mul (-(p / b))
      apply dj.congr_deriv; rw [eq]; dsimp only [id_eq]; field_simp
    have continuous_pgf : Continuous (transientPGF a b y z) := by
      unfold transientPGF meanTraj; fun_prop
    have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (fun u _ ↦ deriv u) (continuous_pgf.intervalIntegrable ..)
    unfold occupationPGF
    rw [I]
    simp only [mul_zero, exp_zero, mul_one]
    dsimp [p, c]
    ring
  · intro hc
    change c = 0 at hc
    unfold occupationPGF
    simp only [eq, hc, zero_mul, exp_zero, mul_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    change _ = p
    field_simp

-- Uniform summability holds on the whole half-line because the transient mean is bounded.
-- Use |z| in the envelope: z itself need not be nonnegative or lie inside the unit disk.
private lemma mixture_series {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (z : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ t ∂μ, 0 ≤ t) :
    HasSum (fun n : ℕ ↦ (∫ t, transientPMF a b y t n ∂μ) * z ^ n)
      (∫ t, transientPGF a b y z t ∂μ) := by
  let C := (y + a / b) * |z|
  let B (n : ℕ) := C ^ n / n.factorial
  have sB : Summable B := Real.summable_pow_div_factorial C
  simp_rw [← integral_mul_const]
  apply hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
  · intro n; exact ((mass_cont a b y n).mul continuous_const).aestronglyMeasurable
  · intro n; filter_upwards [hs] with t ht
    have h := mean_bounds ha hb hy ht
    have h0 : 0 ≤ meanTraj a b y t := h.1
    rw [mass_weight ha hb hy ht, weight, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ exp (-meanTraj a b y t) * meanTraj a b y t ^ n / n.factorial), abs_pow]
    change _ ≤ (((y + a / b) * |z|) ^ n) / n.factorial
    rw [mul_pow, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : exp (-meanTraj a b y t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h0)
    exact (mul_le_of_le_one_left (pow_nonneg h0 n) e).trans (pow_le_pow_left₀ h0 h.2 n)
  · exact Eventually.of_forall fun _ ↦ sB
  · exact integrable_const _
  · exact hs.mono (fun t ht ↦ mass_pgf ha hb hy ht z)

private lemma occupation_series {a b y T : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y)
    (hT : 0 < T) (z : ℝ) : HasSum (fun n ↦
      occupationPMF a b y T n * z ^ n) (occupationPGF a b y T z) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have h := (mixture_series ha hb hy z μ ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
    ht.1.le)).mul_left (1 / T)
  simpa only [occupationPMF, occupationPGF, intervalIntegral.integral_of_le hT.le, μ,
    mul_assoc] using h

private lemma occupation_limit {a b y : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun T ↦ occupationPMF a b y T n) atTop
      (𝓝 ((poissonMeasure (a / b).toNNReal).real {n})) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let f (t : ℝ) := transientPMF a b y t n
  let c := (poissonMeasure (a / b).toNNReal).real {n}
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (T s : ℝ) ↦ f (T * s)) (f := fun _ ↦ c) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun T ↦
      ((mass_cont a b y n).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun T ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mass_bounds a b y (T * u) n).1]
      exact (mass_bounds ..).2)
    (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      (mass_limit (a := a) (y := y) hb n).comp (tendsto_id.atTop_mul_const hu.1))
  have ee : (∫ _ : ℝ, c ∂μ) = c := by simp [μ]
  rw [ee] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  unfold occupationPMF; change (∫ u in Ioc (0 : ℝ) 1, f (T * u)) = _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f hT.ne']
  simp [f, one_div]

/-- **Transient laws and occupation generating functions of a birth–death process.**
For constitutive transcription `∅ →α X →β ∅` with `α > 0`, `β > 0`,
initial mean `y₀ ≥ 0` and horizon `T > 0`, let `y(t) = c * exp(-β*t) + α/β`
with `c = y₀ - α/β`, and `u = z - 1`. Then: the mean solves `y' = α - β*y`
with `y(0) = y₀`; the Poisson curve `Poisson(y(t))` satisfies the chemical
master equation at every count and time `t ≥ 0`, one-sidedly on `Set.Ici 0`;
it is the unique nonnegative solution of total mass 1 with initial law `Poisson(y₀)`;
its generating function is `G(z; t) = exp(u * y(t))` with convergence to
`Poisson(α/β)` as `t → ∞`; the uniform time average has generating function
`H(z) = e^{u*α/β} / (β*T) * (Ei(u*c) - Ei(u*c*e^{-β*T}))` when `u*c ≠ 0`
and `H(z) = e^{u*α/β}` when `u*c = 0`, with `Ei` the
`MetaMathlibExt.realExponentialIntegral` (principal value for positive
arguments); for any probability sampling law on nonnegative times the mixture
of transient laws has generating function `E_f[G(z; t)]`, in particular the
uniform average satisfies `HasSum` with `H(z)`; and the time-averaged counts
converge to the stationary Poisson law as `T → ∞`. This last limit concerns time-averaged
state probabilities, not a sample-path claim.
The hypotheses `y₀ ≥ 0` and `T > 0` supply the source's implicit
nonnegativity of the Poisson mean and positivity of the sampling horizon;
nonnegativity, total mass 1 and one-sided differentiability supply the
uniqueness class, and the sampling law is supported on `t ≥ 0`.

The proof uses bounded uniqueness for the deterministic-start immigration–death forward
system on the difference of two solutions plus its zero-start solution. This avoids assuming
that the initial count is deterministic. The entire exponential integral gives a primitive
on either side of zero, and an absolute exponential-series bound justifies mixing even at
negative generating-function arguments.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled",
PLoS Computational Biology 18 (2022), e1010492, section on stochastic models
and occupation measures, Eqs. (8)–(16),
https://doi.org/10.1371/journal.pcbi.1010492. -/
public theorem occupation_generating_function
    (α β y₀ T z : ℝ) (hα : 0 < α) (hβ : 0 < β) (hy₀ : 0 ≤ y₀) (hT : 0 < T) :
    (meanTraj α β y₀ 0 = y₀ ∧
      ∀ t : ℝ, HasDerivAt (meanTraj α β y₀) (α - β * meanTraj α β y₀ t) t) ∧
    (∀ x : ℕ, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun t => transientPMF α β y₀ t x)
        (ProbabilityTheory.immigrationDeathFlow α β (fun x => transientPMF α β y₀ t x) x)
        (Set.Ici 0) t) ∧
    (∀ p : ℝ → ℕ → ℝ,
      (∀ x : ℕ, p 0 x = (ProbabilityTheory.poissonMeasure (Real.toNNReal y₀)).real {x}) →
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℕ, 0 ≤ p t x) →
      (∀ t : ℝ, 0 ≤ t → HasSum (p t) 1) →
      (∀ x : ℕ, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun u => p u x) (ProbabilityTheory.immigrationDeathFlow α β (p t) x)
          (Set.Ici 0) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ x : ℕ, p t x = transientPMF α β y₀ t x) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasSum (fun x : ℕ => transientPMF α β y₀ t x * z ^ x)
        (transientPGF α β y₀ z t)) ∧
    (∀ x : ℕ, Tendsto (fun t => transientPMF α β y₀ t x) atTop
      (nhds ((ProbabilityTheory.poissonMeasure
        (Real.toNNReal (α / β))).real {x}))) ∧
    (((z - 1) * (y₀ - α / β) ≠ 0 →
      occupationPGF α β y₀ T z =
        Real.exp ((z - 1) * (α / β)) / (β * T) *
          (MetaMathlibExt.realExponentialIntegral ((z - 1) * (y₀ - α / β)) -
            MetaMathlibExt.realExponentialIntegral
              ((z - 1) * (y₀ - α / β) * Real.exp (-β * T)))) ∧
      ((z - 1) * (y₀ - α / β) = 0 →
      occupationPGF α β y₀ T z = Real.exp ((z - 1) * (α / β)))) ∧
    (∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ t ∂μ, 0 ≤ t) →
      HasSum (fun x : ℕ => mixturePMF α β y₀ μ x * z ^ x)
        (mixturePGF α β y₀ μ z)) ∧
    (HasSum (fun x : ℕ => occupationPMF α β y₀ T x * z ^ x)
      (occupationPGF α β y₀ T z)) ∧
    (∀ x : ℕ, Tendsto (fun T => occupationPMF α β y₀ T x) atTop
      (nhds ((ProbabilityTheory.poissonMeasure
        (Real.toNNReal (α / β))).real {x}))) := by
  exact ⟨⟨mean_zero .., fun t ↦ mean_deriv α β y₀ t hβ.ne'⟩,
    mass_deriv hα.le hβ hy₀, unique_mass hα.le hβ hy₀,
    fun t ht ↦ mass_pgf hα.le hβ hy₀ ht z, mass_limit hβ,
    uniform_ei hβ hT, fun μ _ hs ↦ mixture_series hα.le hβ hy₀ z μ hs,
    occupation_series hα.le hβ hy₀ hT z, occupation_limit hβ⟩

end WantedExt.Biology.TransientBirthDeathOccupationWanted
