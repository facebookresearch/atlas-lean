/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.ErlangCIntegralLimit
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Continuous extension of the Erlang C delay formula -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

private noncomputable abbrev poly (a : ℝ) (n : ℕ) (x : ℝ) := (1 + x) ^ n * exp (-a * x)
private noncomputable abbrev J (a : ℝ) (n : ℕ) := ∫ x in Ioi (0 : ℝ), poly a n x
private noncomputable abbrev integrand (a s x : ℝ) := a * x * (1 + x) ^ (s - 1) * exp (-(a * x))

private lemma poly_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) : IntegrableOn (poly a n) (Ioi 0) := by
  have hm (m : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ m * exp (-a * x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (p := 1) one_pos ha
  have h := integrable_finsetSum (s := range (n + 1))
    (fun m _ ↦ (hm m).mul_const (n.choose m : ℝ))
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [poly]; rw [add_comm (1 : ℝ), add_pow, sum_mul]
  exact sum_congr rfl fun m _ ↦ by simp; ring

private lemma integral_integer {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), integrand a (k + 1 : ℕ) x) = 1 +
      (((k + 1 : ℕ) : ℝ) - a) * (k.factorial / a ^ (k + 1)) *
        ∑ j ∈ range (k + 1), a ^ j / j.factorial := by
  -- Substituting y = a(1+x) identifies each shifted moment with an upper incomplete gamma sum.
  have moment (n : ℕ) : J a n = n.factorial / a ^ (n + 1) *
      ∑ j ∈ range (n + 1), a ^ j / j.factorial := by
    let F (y : ℝ) := y ^ n * exp (-y)
    have shift := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft 1).measurableEmbedding (fun y ↦ F (a * y)) (Ioi 1)
    rw [preimage_const_add_Ioi, sub_self] at shift
    have tail : (∫ y in Ioi a, F y) = upperIncompleteGamma (n + 1) a := by
      simp [F, upperIncompleteGamma]
    have h := shift.trans (integral_comp_mul_left_Ioi F 1 ha)
    simp only [mul_one, smul_eq_mul, tail, upperIncompleteGamma_natCast_add_one n ha.le] at h
    have scale (x : ℝ) : F (a * (1 + x)) = (a ^ n * exp (-a)) * poly a n x := by
      simp only [F, poly, mul_pow, show -(a * (1 + x)) = -a + -a * x by ring, exp_add]
      ring
    simp_rw [scale] at h
    rw [integral_const_mul] at h
    change a ^ n * exp (-a) * J a n = _ at h
    apply (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n ha.ne') (exp_pos (-a)).ne'))
    rw [h, pow_succ]; field_simp
  have eqn (x : ℝ) : integrand a (k + 1 : ℕ) x = a * (poly a (k + 1) x - poly a k x) := by
    simp only [integrand, Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, poly, pow_succ,
      neg_mul]; ring
  simp_rw [eqn]; rw [integral_const_mul, integral_sub (poly_integrable ha _) (poly_integrable ha _)]
  change a * (J a (k + 1) - J a k) = _
  rw [moment (k + 1), moment k, sum_range_succ _ (k + 1), Nat.factorial_succ, Nat.cast_mul,
    pow_succ a (k + 1)]
  field_simp; ring

private lemma integrand_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (s : ℝ) :
    0 < integrand a s x := by unfold integrand; positivity

-- An integer power above the real exponent supplies an integrable majorant on the ray.
private lemma integrand_integrable {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (integrand a s) (Ioi 0) := by
  let m := ⌈s - 1⌉₊
  apply ((poly_integrable ha (m + 1)).const_mul a).mono' (by unfold integrand; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (integrand_pos ha hx s)]
  have hbase : 1 ≤ 1 + x := le_add_of_nonneg_right (le_of_lt hx)
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil (s - 1))
  rw [Real.rpow_natCast] at hpow
  calc integrand a s x ≤ a * ((1 + x) ^ m * (1 + x) * exp (-a * x)) := by
         change a * x * _ * exp (-(a * x)) ≤ _
         rw [← neg_mul, mul_assoc (a * x), mul_assoc a]
         apply mul_le_mul_of_nonneg_left _ ha.le
         rw [← mul_assoc, mul_comm ((1 + x) ^ m)]
         exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : x ≤ 1 + x) hpow
           (Real.rpow_nonneg (by linarith) _) (by linarith)) (exp_pos _).le
    _ = a * poly a (m + 1) x := by rw [poly, pow_succ]

private lemma integral_pos_on_ray {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ x > 0, 0 < f x) : 0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with x hx; exact (hp x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hi,
    Set.inter_eq_right.mpr (fun x hx ↦ (hp x hx).ne'), Real.volume_Ioi]; simp

private lemma integer_delay {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : a < n) :
    let tail := a ^ n / ((n.factorial : ℝ) * (1 - a / n))
    (∫ x in Ioi (0 : ℝ), integrand a n x)⁻¹ =
      tail / ((∑ k ∈ range n, a ^ k / k.factorial) + tail) := by
  cases n with
  | zero => simp at hn; linarith
  | succ k =>
    intro tail
    let S := ∑ j ∈ range (k + 1), a ^ j / j.factorial
    have hcap : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have htail : 0 < tail := div_pos (pow_pos ha _)
      (mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hcap).mpr hn)))
    have hS : 0 ≤ S := sum_nonneg (fun _ _ ↦ by positivity)
    have hrecip : (k + 1 - a) * (k.factorial / a ^ (k + 1)) = 1 / tail := by
      dsimp only [tail]; rw [one_div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    rw [integral_integer ha, Nat.cast_succ, hrecip]
    change (1 + 1 / tail * S)⁻¹ = tail / (S + tail)
    field_simp [htail.ne', (add_pos_of_nonneg_of_pos hS htail).ne']; ring

/-- **The Erlang C formula for real server counts.**
For offered load $a>0$ and real staffing $s>a$, put
$C(s,a)=(\int_0^\infty at(1+t)^{s-1}e^{-at}\,dt)^{-1}$. At an integer $n>a$ it is the Erlang C
value $u/(\sum_{j=0}^{n-1}a^j/j!+u)$, where $u=a^n/(n!(1-a/n))$. For fixed $a$ it decreases
strictly as $s$ increases. For each $\beta>0$, $C(a+\beta\sqrt a,a)$ converges as $a\to\infty$
to $(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$, using the standard normal CDF and density. The
staffing level $a+\beta\sqrt a$ in this limit is a real number, so no rounding is needed.

Source claims: Monotonicity in the offered load $a$ at fixed $\beta$ is a different question.
Janssen, van Leeuwaarden and Zwart pose it as Conjecture 2 in their *Queueing Systems* note.
D’Auria’s preprint (Theorem 1) states that, for each fixed $\beta>0$, $C(a+\beta\sqrt a,a)$
decreases strictly in $a$, so that $C(a+\beta\sqrt a,a)>(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$
for every $a>0$. D’Auria compares the tails of $(1+X_a)^{\sqrt a}$, where $X_a$ has density
$at(1+t)^{a-1}e^{-at}$ for $t>0$. The source is a preprint; no published version is listed.

Sources:
- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *Refining Square Root Staffing by
  Expanding Erlang C*, [§2, (2.1), (2.5), and Theorem 3](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf#page=3),
  for the continuation to real staffing and the square-root staffing limit.
- I. Adan and J. Resing, *Queueing Systems* (2015),
  [§5.1, (5.1), p. 44](https://www.win.tue.nl/~iadan/queueing.pdf#page=44),
  for the integer-server delay probability.
- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *A lower bound for the Erlang C
  formula in the Halfin–Whitt regime*, Queueing Systems 68 (2011), 361–363,
  [p. 363](https://doi.org/10.1007/s11134-011-9244-z), for Conjecture 2 and its distinction from
  monotonicity in $s$.
- B. D’Auria, *A short note on the monotonicity of the Erlang C formula in the Halfin–Whitt
  regime*, [arXiv:1112.3689v1](https://arxiv.org/abs/1112.3689v1) (2011), equations (3)–(4) and
  Theorem 1 with its proof, equations (5)–(7).
- Strict decrease in $s$ at fixed $a$ is derived here: the integrand increases strictly in $s$
  for $t>0$. -/
theorem erlangC_real_server_formula :
    let C := fun s a : ℝ ↦ (∫ x in Ioi (0 : ℝ), a * x * (1 + x) ^ (s - 1) * exp (-(a * x)))⁻¹
    (∀ (a : ℝ), 0 < a → ∀ n : ℕ, a < n →
      let u := a ^ n / ((n.factorial : ℝ) * (1 - a / n))
      C n a = u / ((∑ j ∈ range n, a ^ j / j.factorial) + u)) ∧
    (∀ (a : ℝ), 0 < a → StrictAntiOn (fun s ↦ C s a) (Ioi a)) ∧
    ∀ β : ℝ, 0 < β → Tendsto (fun a ↦ C (a + β * √a) a) atTop
      (𝓝 (1 + β * BerryEsseenModel.normalCDF β / gaussianPDFReal 0 1 β)⁻¹) := by
  intro C
  refine ⟨fun a ha n hn ↦ integer_delay ha n hn, ?_, ?_⟩
  · intro a ha s _ t _ hst
    have hint := integrand_integrable ha
    have hp (u : ℝ) := integral_pos_on_ray (hint u) (fun x hx ↦ integrand_pos ha hx u)
    apply (inv_lt_inv₀ (hp t) (hp s)).mpr
    rw [← sub_pos, ← integral_sub (hint t) (hint s)]
    refine integral_pos_on_ray ((hint t).sub (hint s)) fun x hx ↦ sub_pos.mpr ?_
    unfold integrand; gcongr
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  · intro β hβ
    have hΦ : 0 ≤ BerryEsseenModel.normalCDF β := cdf_nonneg _ _
    have hφ := gaussianPDFReal_pos 0 1 β one_ne_zero
    exact (erlangC_integral_limit hβ).inv₀ (by positivity)

end ProbabilityTheory
