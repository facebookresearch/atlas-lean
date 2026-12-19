/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Riesz–Thorin interpolation for step functions on a measure space

Let `T` act on complex functions on a measure space `(α, μ)`, linearly (almost everywhere) on
step functions `∑ c_k 1_{A_k}` over a fixed finite family of disjoint sets of finite measure, with
`‖Tf‖_2 ≤ M₀ ‖f‖_2` and `‖Tf‖_r ≤ M₁ ‖f‖_r`. For `θ ∈ (0, 1)` and `1/p = (1-θ)/2 + θ/r`, the
pairing of `T f` with a step function `g` satisfies the bilinear Riesz–Thorin bound
`|∫ Tf · g| ≤ M₀^{1-θ} M₁^θ ‖f‖_p ‖g‖_q`, `q` the conjugate exponent of `p`.

The proof is Thorin's: the coefficients are deformed along the analytic family
`c ↦ (c/|c|) |c|^{λ(z)} N^{1-λ(z)}`, the pairing becomes a finite exponential sum in `z`, its
values on the lines `Re z = 0` and `Re z = 1` are bounded by Hölder and the two endpoint bounds,
and the three-lines theorem (`Complex.HadamardThreeLines`) interpolates. No constant is lost: the
deformation is normalized so that both endpoint norms are exactly `‖f‖_p` and `‖g‖_q`.

## Main results

* `eLpNorm_stepFun`: `‖∑ c_k 1_{A_k}‖_t = (∑ |c_k|^t μ(A_k))^{1/t}` for disjoint `A_k`.
* `enorm_integral_mul_le`: Hölder for `‖∫ F G‖ₑ`, no measurability needed.
* `norm_integral_mul_le_interp`: the bilinear Riesz–Thorin bound for step functions.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep

open MeasureTheory Complex Filter Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ### Step functions over disjoint families -/

/- The step function `∑_{k ∈ s} c_k 1_{A_k}`. -/
def stepFun {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Set α) (x : α) : ℂ :=
  ∑ k ∈ s, (A k).indicator (fun _ => c k) x

section stepFun

variable {ι : Type*} {s : Finset ι} {A : ι → Set α}

omit [MeasurableSpace α] in
lemma stepFun_eq_of_mem (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℂ) {j : ι} (hj : j ∈ s)
    {x : α} (hx : x ∈ A j) : stepFun s c A x = c j := by
  unfold stepFun
  rw [Finset.sum_eq_single j]
  · simp [hx]
  · intro k hk hkj
    have : x ∉ A k := fun hxk => Set.disjoint_left.mp (hd hk hj hkj) hxk hx
    simp [this]
  · intro h
    exact absurd hj h

omit [MeasurableSpace α] in
lemma stepFun_eq_zero (c : ι → ℂ) {x : α} (hx : ∀ k ∈ s, x ∉ A k) : stepFun s c A x = 0 := by
  unfold stepFun
  exact Finset.sum_eq_zero fun k hk => by simp [hx k hk]

lemma aestronglyMeasurable_stepFun (hAm : ∀ k ∈ s, MeasurableSet (A k)) (c : ι → ℂ) :
    AEStronglyMeasurable (stepFun s c A) μ := by
  unfold stepFun
  exact Finset.aestronglyMeasurable_fun_sum s fun k hk =>
    (stronglyMeasurable_const.indicator (hAm k hk)).aestronglyMeasurable

omit [MeasurableSpace α] in
lemma enorm_stepFun_rpow (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℂ) {t : ℝ} (ht : 0 < t)
    (x : α) : ‖stepFun s c A x‖ₑ ^ t = ∑ k ∈ s, (A k).indicator (fun _ => ‖c k‖ₑ ^ t) x := by
  by_cases h : ∃ j ∈ s, x ∈ A j
  · obtain ⟨j, hj, hx⟩ := h
    rw [stepFun_eq_of_mem hd c hj hx, Finset.sum_eq_single j]
    · simp [hx]
    · intro k hk hkj
      have : x ∉ A k := fun hxk => Set.disjoint_left.mp (hd hk hj hkj) hxk hx
      simp [this]
    · intro h'
      exact absurd hj h'
  · push Not at h
    rw [stepFun_eq_zero c h, eNorm_zero, ENNReal.zero_rpow_of_pos ht]
    exact (Finset.sum_eq_zero fun k hk => by simp [h k hk]).symm

lemma lintegral_enorm_stepFun_rpow (hAm : ∀ k ∈ s, MeasurableSet (A k))
    (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ‖stepFun s c A x‖ₑ ^ t ∂μ = ∑ k ∈ s, ‖c k‖ₑ ^ t * μ (A k) := by
  simp_rw [enorm_stepFun_rpow hd c ht]
  rw [lintegral_finsetSum' s fun k hk => (measurable_const.indicator (hAm k hk)).aemeasurable]
  exact Finset.sum_congr rfl fun k hk => lintegral_indicator_const (hAm k hk) _

/- **`L^t` norm of a step function over a disjoint family of sets of finite measure.** -/
lemma eLpNorm_stepFun (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, μ (A k) < ⊤)
    (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    eLpNorm (stepFun s c A) (ENNReal.ofReal t) μ =
      ENNReal.ofReal ((∑ k ∈ s, ‖c k‖ ^ t * (μ (A k)).toReal) ^ (1 / t)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using ht) ENNReal.ofReal_ne_top
      (aestronglyMeasurable_stepFun hAm c),
    ENNReal.toReal_ofReal ht.le, lintegral_enorm_stepFun_rpow hAm hd c ht]
  have hsum : ∑ k ∈ s, ‖c k‖ₑ ^ t * μ (A k) =
      ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ t * (μ (A k)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht.le, ENNReal.ofReal_toReal (hAf k hk).ne]
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun k _ => by positivity) (by positivity)]

end stepFun

/-! ### Hölder for the pairing -/

/- **Hölder for `‖∫ F G‖ₑ`** (no measurability needed). -/
lemma enorm_integral_mul_le {F G : α → ℂ} {s s' : ℝ} (h : s.HolderConjugate s') :
    ‖∫ x, F x * G x ∂μ‖ₑ ≤
      eLpNorm F (ENNReal.ofReal s) μ * eLpNorm G (ENNReal.ofReal s') μ := by
  have := h.ennrealOfReal
  by_cases hm : AEStronglyMeasurable (fun x => F x * G x) μ
  · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have h1 := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := F) (f := G)
      (p := ENNReal.ofReal s) (q := ENNReal.ofReal s') (r := 1) one_pos
    rw [eLpNorm_one_eq_lintegral_eNorm (by rw [smul_eq_mul]; exact hm)] at h1
    simpa [smul_eq_mul] using h1
  · rw [integral_undef fun hi => hm hi.aestronglyMeasurable, eNorm_zero]
    exact zero_le

/-! ### The analytic family of coefficients -/

/- The analytic deformation `c ↦ (c/|c|) · |c|^λ · N^{1-λ}` of a coefficient (`0 ↦ 0`). -/
def phase (lam : ℂ) (N : ℝ) (c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * cexp (lam * (Real.log ‖c‖ : ℂ) + (1 - lam) * (Real.log N : ℂ))

lemma phase_zero (lam : ℂ) (N : ℝ) : phase lam N 0 = 0 := by simp [phase]

lemma phase_one (N : ℝ) (c : ℂ) : phase 1 N c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact phase_zero _ _
  · have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    simp only [phase, one_mul, sub_self, zero_mul, add_zero]
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hc), div_mul_cancel₀ c hn]

lemma norm_phase (lam : ℂ) (N : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ‖phase lam N c‖ = Real.exp (lam.re * Real.log ‖c‖ + (1 - lam.re) * Real.log N) := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [phase, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn,
    one_mul, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re]

lemma norm_phase_le (lam : ℂ) (N : ℝ) (c : ℂ) {R : ℝ} (hR : |lam.re| ≤ R) :
    ‖phase lam N c‖ ≤ Real.exp (R * |Real.log ‖c‖ - Real.log N| + |Real.log N|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [phase_zero, norm_zero]
    exact (Real.exp_pos _).le
  · rw [norm_phase lam N hc, Real.exp_le_exp]
    have h1 : lam.re * Real.log ‖c‖ + (1 - lam.re) * Real.log N =
        lam.re * (Real.log ‖c‖ - Real.log N) + Real.log N := by ring
    rw [h1]
    have h2 : lam.re * (Real.log ‖c‖ - Real.log N) ≤ R * |Real.log ‖c‖ - Real.log N| := by
      calc lam.re * (Real.log ‖c‖ - Real.log N)
          ≤ |lam.re * (Real.log ‖c‖ - Real.log N)| := le_abs_self _
        _ = |lam.re| * |Real.log ‖c‖ - Real.log N| := abs_mul _ _
        _ ≤ R * |Real.log ‖c‖ - Real.log N| :=
            mul_le_mul_of_nonneg_right hR (abs_nonneg _)
    linarith [le_abs_self (Real.log N)]

/- `‖phase λ N c‖^t = |c|^p N^{t-p}` when `Re λ · t = p`. -/
lemma norm_phase_rpow {lam : ℂ} {N t p : ℝ} (hN : 0 < N) (hp : 0 < p) (hlt : lam.re * t = p)
    (c : ℂ) : ‖phase lam N c‖ ^ t = ‖c‖ ^ p * N ^ (t - p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [phase_zero, norm_zero, Real.zero_rpow hp.ne', zero_mul]
    rcases eq_or_ne t 0 with rfl | ht
    · simp at hlt; linarith
    · exact Real.zero_rpow ht
  · rw [norm_phase lam N hc, ← Real.exp_mul, Real.rpow_def_of_pos (norm_pos_iff.mpr hc),
      Real.rpow_def_of_pos hN, ← Real.exp_add]
    congr 1
    linear_combination (Real.log ‖c‖ - Real.log N) * hlt

/- **The deformed step function has exactly the normalized norm.** If `N^p = ∑ |c_k|^p μ(A_k)`
and `Re λ · t = p`, then `‖∑ phase λ N c_k 1_{A_k}‖_t = N`. -/
lemma eLpNorm_stepFun_phase {ι : Type*} {s : Finset ι} {A : ι → Set α}
    (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, μ (A k) < ⊤)
    (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℂ) {lam : ℂ} {t p : ℝ} (ht : 0 < t)
    (hp : 0 < p) (hlt : lam.re * t = p)
    (hNpos : 0 < (∑ k ∈ s, ‖c k‖ ^ p * (μ (A k)).toReal) ^ (1 / p)) :
    eLpNorm (stepFun s (fun k => phase lam ((∑ k ∈ s, ‖c k‖ ^ p * (μ (A k)).toReal) ^ (1 / p))
      (c k)) A) (ENNReal.ofReal t) μ =
      ENNReal.ofReal ((∑ k ∈ s, ‖c k‖ ^ p * (μ (A k)).toReal) ^ (1 / p)) := by
  set S := ∑ k ∈ s, ‖c k‖ ^ p * (μ (A k)).toReal with hS
  set N := S ^ (1 / p) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hNp : N ^ p = S := by
    rw [hN, ← Real.rpow_mul hS0, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [eLpNorm_stepFun hAm hAf hd _ ht]
  congr 1
  simp_rw [norm_phase_rpow hNpos hp hlt]
  have : ∑ k ∈ s, ‖c k‖ ^ p * N ^ (t - p) * (μ (A k)).toReal = N ^ t := by
    rw [show ∑ k ∈ s, ‖c k‖ ^ p * N ^ (t - p) * (μ (A k)).toReal = N ^ (t - p) * S by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
      ← hNp, ← Real.rpow_add hNpos]
    ring_nf
  rw [this, ← Real.rpow_mul hNpos.le, mul_one_div_cancel ht.ne', Real.rpow_one]

/-! ### The pairing as a finite double sum -/

omit [MeasurableSpace α] in
lemma indicator_const_eq_mul (B : Set α) (d : ℂ) (x : α) :
    B.indicator (fun _ => d) x = d * B.indicator (1 : α → ℂ) x := by
  by_cases hx : x ∈ B <;> simp [hx]

/- **The pairing of `T f` with `g` expands into the finite double sum** of coefficient products
times the elementary pairings `∫ T(1_{A_k}) 1_{B_l}`. -/
lemma integral_stepFun_mul_stepFun (T : (α → ℂ) → α → ℂ) {ι κ : Type*} {s : Finset ι}
    {A : ι → Set α} {t : Finset κ} {B : κ → Set α}
    (hlin : ∀ c : ι → ℂ, T (stepFun s c A) =ᵐ[μ] fun x => ∑ k ∈ s, c k * T ((A k).indicator 1) x)
    (hint : ∀ k ∈ s, ∀ l ∈ t,
      Integrable (fun x => T ((A k).indicator 1) x * (B l).indicator (1 : α → ℂ) x) μ)
    (c : ι → ℂ) (d : κ → ℂ) :
    ∫ x, T (stepFun s c A) x * stepFun t d B x ∂μ =
      ∑ k ∈ s, ∑ l ∈ t, c k * d l * ∫ x, T ((A k).indicator 1) x * (B l).indicator 1 x ∂μ := by
  have hae : (fun x => T (stepFun s c A) x * stepFun t d B x) =ᵐ[μ]
      fun x => ∑ k ∈ s, ∑ l ∈ t,
        c k * d l * (T ((A k).indicator 1) x * (B l).indicator (1 : α → ℂ) x) := by
    filter_upwards [hlin c] with x hx
    rw [hx, stepFun, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [indicator_const_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun k hk =>
    integrable_finsetSum _ fun l hl => (hint k hk l hl).const_mul _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun l hl => (hint k hk l hl).const_mul _]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-! ### Riesz–Thorin for step functions -/

/-- **Bilinear Riesz–Thorin interpolation for step functions.** Let $T$ map complex functions
on a measure space $(\alpha, \mu)$ to complex functions, satisfying
$\|Tf\|_{L^2} \le M_0 \|f\|_{L^2}$ and $\|Tf\|_{L^r} \le M_1 \|f\|_{L^r}$ (with $r > 1$ and
$M_0, M_1 \ge 0$) for all almost everywhere strongly measurable $f$, and almost everywhere
linear on step functions over a disjoint finite family of measurable sets of finite measure.
For $0 < \theta < 1$, $1/p = (1 - \theta)/2 + \theta/r$, and conjugate exponent $q$ of $p$,
every pair of step functions $f, g$ supported on disjoint finite families of finite-measure
measurable sets satisfies
$|\int (Tf)\,g\,d\mu| \le M_0^{1-\theta} M_1^{\theta}\,\|f\|_{L^p}\,\|g\|_{L^q}$.

Source: [Grafakos (2014), Theorem 1.3.4, pp. 37–41][grafakos2014classical] (adapted to
$p_0 = 2$ and bilinear pairings of step functions, as used in
[Bañuelos and Janakiraman (2008), Lemma 4.1][banuelos2008beurling]). -/
theorem norm_integral_mul_le_interp (T : (α → ℂ) → α → ℂ) {r M₀ M₁ θ p q : ℝ}
    (hr : 1 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp : 1 / p = (1 - θ) / 2 + θ / r) (hpq : p.HolderConjugate q)
    (h₀ : ∀ f : α → ℂ, AEStronglyMeasurable f μ →
      eLpNorm (T f) (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal 2) μ)
    (h₁ : ∀ f : α → ℂ, AEStronglyMeasurable f μ →
      eLpNorm (T f) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal r) μ)
    {ι κ : Type*} {s : Finset ι} {A : ι → Set α} {t : Finset κ} {B : κ → Set α}
    (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, μ (A k) < ⊤)
    (hAd : (s : Set ι).PairwiseDisjoint A)
    (hBm : ∀ l ∈ t, MeasurableSet (B l)) (hBf : ∀ l ∈ t, μ (B l) < ⊤)
    (hBd : (t : Set κ).PairwiseDisjoint B)
    (hlin : ∀ c : ι → ℂ, T (stepFun s c A) =ᵐ[μ] fun x => ∑ k ∈ s, c k * T ((A k).indicator 1) x)
    (a : ι → ℂ) (b : κ → ℂ) :
    ‖∫ x, T (stepFun s a A) x * stepFun t b B x ∂μ‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (eLpNorm (stepFun s a A) (ENNReal.ofReal p) μ).toReal *
        (eLpNorm (stepFun t b B) (ENNReal.ofReal q) μ).toReal := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hr0 : 0 < r := by linarith
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hrr : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr
  have hr'0 : 0 < r.conjExponent := hrr.symm.pos
  set f := stepFun s a A with hf_def
  set g := stepFun t b B with hg_def
  set Nf := (∑ k ∈ s, ‖a k‖ ^ p * (μ (A k)).toReal) ^ (1 / p) with hNf
  set Ng := (∑ l ∈ t, ‖b l‖ ^ q * (μ (B l)).toReal) ^ (1 / q) with hNg
  have hNf0 : 0 ≤ Nf := Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _
  have hNg0 : 0 ≤ Ng := Real.rpow_nonneg (Finset.sum_nonneg fun l _ => by positivity) _
  have hfp : eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal Nf := eLpNorm_stepFun hAm hAf hAd a hp0
  have hgq : eLpNorm g (ENNReal.ofReal q) μ = ENNReal.ofReal Ng := eLpNorm_stepFun hBm hBf hBd b hq0
  rw [hfp, hgq, ENNReal.toReal_ofReal hNf0, ENNReal.toReal_ofReal hNg0]
  have hRHS0 : 0 ≤ M₀ ^ (1 - θ) * M₁ ^ θ * Nf * Ng := by positivity
  -- degenerate cases: `f = 0` or `g = 0` almost everywhere
  by_cases hNf_pos : Nf = 0
  · have hf0 : f =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp (by rw [hfp, hNf_pos]; simp)
    have hf2 : eLpNorm f (ENNReal.ofReal 2) μ = 0 := by rw [eLpNorm_congr_ae hf0]; simp
    have hTf : T f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp
      (le_antisymm ((h₀ f (aestronglyMeasurable_stepFun hAm a)).trans (by rw [hf2, mul_zero]))
        zero_le)
    have : (fun x => T f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hTf] with x hx
      simp [hx]
    rw [integral_congr_ae this]
    simpa using hRHS0
  by_cases hNg_pos : Ng = 0
  · have hg0 : g =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp (by rw [hgq, hNg_pos]; simp)
    have : (fun x => T f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hg0] with x hx
      simp [hx]
    rw [integral_congr_ae this]
    simpa using hRHS0
  have hNfp : 0 < Nf := lt_of_le_of_ne hNf0 (Ne.symm hNf_pos)
  have hNgp : 0 < Ng := lt_of_le_of_ne hNg0 (Ne.symm hNg_pos)
  -- the elementary pairings are integrable
  have hmemA : ∀ k ∈ s, MemLp (T ((A k).indicator 1)) (ENNReal.ofReal 2) μ := by
    intro k hk
    have hind : MemLp ((A k).indicator (1 : α → ℂ)) (ENNReal.ofReal 2) μ :=
      memLp_indicator_const _ (hAm k hk).nullMeasurableSet 1 (Or.inr (hAf k hk).ne)
    exact lt_of_le_of_lt (h₀ _ hind.aestronglyMeasurable)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hind.eLpNorm_lt_top)
  have hint : ∀ k ∈ s, ∀ l ∈ t,
      Integrable (fun x => T ((A k).indicator 1) x * (B l).indicator (1 : α → ℂ) x) μ := by
    intro k hk l hl
    have := h2.ennrealOfReal
    exact (hmemA k hk).integrable_mul (q := ENNReal.ofReal 2)
      (memLp_indicator_const _ (hBm l hl).nullMeasurableSet 1 (Or.inr (hBf l hl).ne))
  -- the analytic family
  let lam : ℂ → ℂ := fun z => (p : ℂ) * ((1 - z) / 2 + z / r)
  let nu : ℂ → ℂ := fun z => (q : ℂ) * ((1 - z) / 2 + z * (1 - 1 / r))
  let I : ι → κ → ℂ := fun k l => ∫ x, T ((A k).indicator 1) x * (B l).indicator 1 x ∂μ
  let fz : ℂ → α → ℂ := fun z => stepFun s (fun k => phase (lam z) Nf (a k)) A
  let gz : ℂ → α → ℂ := fun z => stepFun t (fun l => phase (nu z) Ng (b l)) B
  let F : ℂ → ℂ := fun z => ∑ k ∈ s, ∑ l ∈ t,
    phase (lam z) Nf (a k) * phase (nu z) Ng (b l) * I k l
  have hF : ∀ z, F z = ∫ x, T (fz z) x * gz z x ∂μ := fun z =>
    (integral_stepFun_mul_stepFun T hlin hint _ _).symm
  have hlam_re : ∀ z : ℂ, (lam z).re = p * ((1 - z.re) / 2 + z.re / r) := by
    intro z
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have : lam z = (p : ℂ) * ((1 - z) / 2 + z * ((r⁻¹ : ℝ) : ℂ)) := by
      simp only [lam, Complex.ofReal_inv, div_eq_mul_inv]
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re, Complex.sub_re,
      Complex.one_re, div_eq_mul_inv z.re r]
  have hnu_re : ∀ z : ℂ, (nu z).re = q * ((1 - z.re) / 2 + z.re * (1 - 1 / r)) := by
    intro z; simp [nu, Complex.mul_re, Complex.sub_re, Complex.add_re]
  -- differentiability
  have hdiff : Differentiable ℂ F := by
    simp only [F, phase]
    fun_prop
  -- boundedness on the closed strip
  have hbdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ k ∈ s, ∑ l ∈ t,
      Real.exp (p * |Real.log ‖a k‖ - Real.log Nf| + |Real.log Nf|) *
        Real.exp (q * |Real.log ‖b l‖ - Real.log Ng| + |Real.log Ng|) * ‖I k l‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
    have hr1' : 0 ≤ 1 / r := by positivity
    have hl : |(lam z).re| ≤ p := by
      rw [hlam_re, abs_of_nonneg (by
        have : 0 ≤ (1 - z.re) / 2 + z.re / r := by
          have := div_nonneg hz0 hr0.le; nlinarith
        positivity)]
      have : (1 - z.re) / 2 + z.re / r ≤ 1 := by
        have : z.re / r ≤ z.re := div_le_self hz0 hr.le
        nlinarith
      nlinarith
    have hn : |(nu z).re| ≤ q := by
      rw [hnu_re, abs_of_nonneg (by
        have : 0 ≤ (1 - z.re) / 2 + z.re * (1 - 1 / r) := by
          have : 0 ≤ z.re * (1 - 1 / r) := mul_nonneg hz0 (by linarith)
          nlinarith
        positivity)]
      have : (1 - z.re) / 2 + z.re * (1 - 1 / r) ≤ 1 := by nlinarith
      nlinarith
    simp only [Function.comp, F]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_phase_le _ _ _ hl
    · exact norm_phase_le _ _ _ hn
  -- the two lines
  have hline0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ M₀ * Nf * Ng := by
    intro z hz
    have hz' : z.re = 0 := hz
    have hfz : eLpNorm (fz z) (ENNReal.ofReal 2) μ = ENNReal.ofReal Nf :=
      eLpNorm_stepFun_phase hAm hAf hAd a two_pos hp0 (by rw [hlam_re, hz']; ring) hNfp
    have hgz : eLpNorm (gz z) (ENNReal.ofReal 2) μ = ENNReal.ofReal Ng :=
      eLpNorm_stepFun_phase hBm hBf hBd b two_pos hq0 (by rw [hnu_re, hz']; ring) hNgp
    have hT := h₀ (fz z) (aestronglyMeasurable_stepFun hAm _)
    rw [hF, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (enorm_integral_mul_le h2).trans ?_
    calc eLpNorm (T (fz z)) (ENNReal.ofReal 2) μ * eLpNorm (gz z) (ENNReal.ofReal 2) μ
        ≤ ENNReal.ofReal M₀ * ENNReal.ofReal Nf * ENNReal.ofReal Ng := by
          rw [hgz, ← hfz]; gcongr
      _ = ENNReal.ofReal (M₀ * Nf * Ng) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM₀]
  have hline1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ M₁ * Nf * Ng := by
    intro z hz
    have hz' : z.re = 1 := hz
    have hfz : eLpNorm (fz z) (ENNReal.ofReal r) μ = ENNReal.ofReal Nf :=
      eLpNorm_stepFun_phase hAm hAf hAd a hr0 hp0 (by
        rw [hlam_re, hz']; field_simp
        have := hp; field_simp at this; linarith) hNfp
    have hgz : eLpNorm (gz z) (ENNReal.ofReal r.conjExponent) μ = ENNReal.ofReal Ng :=
      eLpNorm_stepFun_phase hBm hBf hBd b hr'0 hq0 (by
        rw [hnu_re, hz', Real.conjExponent]
        have : r - 1 ≠ 0 := by linarith
        field_simp
        ring) hNgp
    have hT := h₁ (fz z) (aestronglyMeasurable_stepFun hAm _)
    rw [hF, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (enorm_integral_mul_le hrr).trans ?_
    calc eLpNorm (T (fz z)) (ENNReal.ofReal r) μ *
          eLpNorm (gz z) (ENNReal.ofReal r.conjExponent) μ
        ≤ ENNReal.ofReal M₁ * ENNReal.ofReal Nf * ENNReal.ofReal Ng := by
          rw [hgz, ← hfz]; gcongr
      _ = ENNReal.ofReal (M₁ * Nf * Ng) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM₁]
  -- three lines at `z = θ`
  have hθmem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Complex.ofReal_re,
      Set.mem_Icc]
    exact ⟨hθ0.le, hθ1.le⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hθmem
    hdiff.diffContOnCl hbdd hline0 hline1
  rw [Complex.ofReal_re] at h3
  -- at `z = θ` the deformation is the identity
  have hlamθ : lam θ = 1 := by
    have : p * ((1 - θ) / 2 + θ / r) = 1 := by rw [← hp]; field_simp
    simp only [lam]
    exact_mod_cast this
  have hnuθ : nu θ = 1 := by
    have hpq' := hpq.inv_add_inv_eq_one
    have : q * ((1 - θ) / 2 + θ * (1 - 1 / r)) = 1 := by
      have e1 : (1 - θ) / 2 + θ * (1 - 1 / r) = 1 - 1 / p := by rw [hp]; ring
      have e2 : 1 - 1 / p = q⁻¹ := by rw [one_div]; linarith [hpq']
      rw [e1, e2, mul_inv_cancel₀ hq0.ne']
    simp only [nu]
    exact_mod_cast this
  have hfθ : fz θ = f := by
    simp only [fz, hlamθ, phase_one]; rfl
  have hgθ : gz θ = g := by
    simp only [gz, hnuθ, phase_one]; rfl
  rw [hF, hfθ, hgθ] at h3
  refine h3.trans (le_of_eq ?_)
  have hX : 0 < Nf * Ng := mul_pos hNfp hNgp
  rw [mul_assoc M₀, mul_assoc M₁, Real.mul_rpow hM₀ hX.le, Real.mul_rpow hM₁ hX.le]
  have : (Nf * Ng) ^ (1 - θ) * (Nf * Ng) ^ θ = Nf * Ng := by
    rw [← Real.rpow_add hX]; simp
  calc M₀ ^ (1 - θ) * (Nf * Ng) ^ (1 - θ) * (M₁ ^ θ * (Nf * Ng) ^ θ)
      = M₀ ^ (1 - θ) * M₁ ^ θ * ((Nf * Ng) ^ (1 - θ) * (Nf * Ng) ^ θ) := by ring
    _ = M₀ ^ (1 - θ) * M₁ ^ θ * Nf * Ng := by rw [this]; ring

end MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep
