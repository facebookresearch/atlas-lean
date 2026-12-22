/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Doob's maximal inequalities

For every real `p > 1`, the `p`-th moment of the largest positive part up to time `n` of a
submartingale is at most `(p / (p - 1)) ^ p` times the terminal positive-part moment. For a
martingale the same bound holds for absolute values. Both inequalities admit infinite moments.

The proof caps the finite running maximum, applies the weak maximal inequality to its tails,
and integrates against two measures: the original law and the law weighted by the terminal
value. Hölder's inequality gives the coefficient; monotone convergence removes the cap.
The square-integrable and quadratic-variation estimates below specialize the martingale bound.

## Source

This formalizes the target "Square integrable martingale maximal inequality"
(Lecture 28) of `v1/Atlas/TheoryOfProbability/targets.yaml`, whose v1
formalization `v1/Atlas/TheoryOfProbability/code/SqMartingaleMaximal.lean`
states `E[sup_m |X_m|²] ≤ 4 E[A_∞]` with `A` the predictable quadratic
variation. That statement is false as written: for the constant martingale
`X_m = c ≠ 0`, the predictable quadratic variation is identically `0` while
`E[sup_m |X_m|²] = c² > 0`. The gap is the missing initial term
`E[X_0²]`: for a martingale, `E[X_n²] = E[X_0²] + E[A_n]`. The versions
below therefore state the unconditional bound in terms of `E[X_n²]`, and
recover the book's `A`-form under the (book-implicit) extra hypothesis
`X_0 = 0` almost everywhere.

## Main results

* `MeasureTheory.Martingale.doob_sq_maximal_ineq`: finite-horizon bound
  `∫ (max_{k ≤ n} |f k|)² ≤ 4 ∫ (f n)²`.
* `MeasureTheory.predictableQuadraticVariation`: the predictable quadratic
  variation `A_n = ∑_{k < n} E[(f_{k+1} - f_k)² | ℱ_k]`, the predictable part
  of `f²` in Doob's decomposition.
* `MeasureTheory.Martingale.integral_predictableQuadraticVariation`:
  `∫ A_n = ∫ (f n)² - ∫ (f 0)²`.
* `MeasureTheory.Martingale.doob_sq_maximal_ineq_predictableQuadraticVariation`:
  finite-horizon bound in terms of `A_n` when `f 0 = 0` a.e.
* `MeasureTheory.Martingale.doob_sq_maximal_ineq_iSup`: infinite-horizon
  bound `∫⁻ sup_n |f n|² ≤ 4 ∫⁻ sup_n A_n` when `f 0 = 0` a.e.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-- The running maximum `max_{k ≤ n} |f k|` is measurable. -/
private theorem measurable_runningMax (hmart : Martingale f ℱ μ) (n : ℕ) :
    Measurable (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) := by
  apply Finset.measurable_range_sup''
  intro k _
  have hmeas : Measurable (f k) :=
    (hmart.stronglyMeasurable k).mono (ℱ.le k) |>.measurable
  simpa [Real.norm_eq_abs] using hmeas.norm

/-- The running maximum `max_{k ≤ n} |f k|` is nonnegative. -/
private theorem runningMax_nonneg (n : ℕ) :
    ∀ ω, 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω| := by
  intro ω
  exact le_trans (abs_nonneg (f 0 ω))
    (Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- The running maximum of a square-integrable martingale is square-integrable,
since it is bounded by the sum of the `|f k|`. -/
private theorem memLp_runningMax (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ)
    (n : ℕ) :
    MemLp (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) 2 μ := by
  have hle : ∀ᵐ ω ∂μ, ‖(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k => |f k ω|‖ ≤ ∑ k ∈ Finset.range (n + 1), |f k ω| := by
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (runningMax_nonneg n ω)]
    exact Finset.sup'_le Finset.nonempty_range_add_one (fun k => |f k ω|)
      fun k hk =>
      Finset.single_le_sum (s := Finset.range (n + 1)) (f := fun i => |f i ω|)
        (fun i _ => abs_nonneg _) hk
  have hmeas : AEStronglyMeasurable (fun ω => (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one fun k => |f k ω|) μ :=
    (measurable_runningMax hmart n).aestronglyMeasurable
  exact MemLp.mono' (memLp_finsetSum (Finset.range (n + 1)) fun k _ => (hL2 k).abs)
    hmeas hle

/-- The absolute value of a real martingale is a submartingale. This is the
`φ = |·|` case of "a convex function of a martingale is a submartingale",
proved directly from `|E[X | ℱ]| ≤ E[|X| | ℱ]`. -/
private theorem Martingale.submartingale_abs (hf : Martingale f ℱ μ) :
    Submartingale (fun n ω => |f n ω|) ℱ μ := by
  refine ⟨fun n => ?_, fun i j hij => ?_, fun n => (hf.integrable n).abs⟩
  · simpa [Real.norm_eq_abs] using (hf.stronglyMeasurable n).norm
  · have h1 : μ[f j | ℱ i] =ᵐ[μ] f i := hf.condExp_ae_eq hij
    have h2 : (fun ω => ‖μ[f j | ℱ i] ω‖) ≤ᵐ[μ] μ[(fun ω => ‖f j ω‖) | ℱ i] :=
      norm_condExp_le _
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [← hω1]
    simpa [Real.norm_eq_abs] using hω2

/-- `ENNReal.ofReal` commutes with a finite supremum. -/
private lemma ofReal_sup' {ι : Type*} (s : Finset ι) (b : ι → ℝ) (hs : s.Nonempty) :
    ENNReal.ofReal (s.sup' hs b) = s.sup' hs (fun i => ENNReal.ofReal (b i)) := by
  apply le_antisymm
  · have hex : ∃ i, i ∈ s ∧ s.sup' hs b = b i :=
      Finset.exists_mem_eq_sup' (α := ℝ) hs b
    obtain ⟨i, hi, hieq⟩ := hex
    rw [hieq]
    exact Finset.le_sup' (fun j => ENNReal.ofReal (b j)) hi
  · exact Finset.sup'_le hs (fun i => ENNReal.ofReal (b i)) fun i hi =>
      ENNReal.ofReal_le_ofReal (Finset.le_sup' b hi)

/-- For nonnegative functions, squaring commutes with a finite supremum. -/
private lemma sup'_sq {ι : Type*} (s : Finset ι) (b : ι → ℝ) (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    (s.sup' hs b) ^ 2 = s.sup' hs (fun i => (b i) ^ 2) := by
  apply le_antisymm
  · have hex : ∃ i, i ∈ s ∧ s.sup' hs b = b i :=
      Finset.exists_mem_eq_sup' (α := ℝ) hs b
    obtain ⟨i, hi, hieq⟩ := hex
    rw [hieq]
    exact Finset.le_sup' (fun j => (b j) ^ 2) hi
  · exact Finset.sup'_le hs (fun i => (b i) ^ 2) fun i hi =>
      pow_le_pow_left₀ (hb i hi) (Finset.le_sup' b hi) 2

open Set in
/-- Integrate the tail bound against the powers for `p` and `p - 1`, using the
terminal value as the density of the measure in the second layer-cake formula. -/
private lemma moment_le_mixed {M : Ω → ℝ} {Y : Ω → ℝ≥0∞}
    (hM : Measurable M) (h0 : ∀ ω, 0 ≤ M ω) (hY : Measurable Y) {p : ℝ} (hp : 1 < p)
    (htail : ∀ a : ℝ, 0 < a → ENNReal.ofReal a * μ {ω | a ≤ M ω} ≤
      μ.withDensity Y {ω | a ≤ M ω}) :
    ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂μ ≤ ENNReal.ofReal (p / (p - 1)) *
      ∫⁻ ω, Y ω * ENNReal.ofReal (M ω) ^ (p - 1) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 := sub_pos.mpr hp
  let ν := μ.withDensity Y
  have layer (ρ : Measure Ω) (r : ℝ) (hr : 0 < r) :
      ∫⁻ ω, ENNReal.ofReal (M ω) ^ r ∂ρ = ENNReal.ofReal r *
        ∫⁻ a in Ioi 0, ρ {ω | a ≤ M ω} * ENNReal.ofReal (a ^ (r - 1)) := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (h0 _) hr.le]
    exact lintegral_rpow_eq_lintegral_meas_le_mul ρ (Filter.Eventually.of_forall h0)
      hM.aemeasurable hr
  have hstep (a : ℝ) (ha : 0 < a) :
      μ {ω | a ≤ M ω} * ENNReal.ofReal (a ^ (p - 1)) ≤
        ν {ω | a ≤ M ω} * ENNReal.ofReal (a ^ (p - 1 - 1)) := by
    have heq : a ^ (p - 1) = a * a ^ (p - 1 - 1) := by
      nth_rw 1 [← sub_add_cancel (p - 1) 1, Real.rpow_add ha, Real.rpow_one, mul_comm]
    rw [heq, ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_comm (μ _)]
    exact mul_le_mul_left (htail a ha) _
  have hcoeff : ENNReal.ofReal p =
      ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp0.le hp1.le), div_mul_cancel₀ _ hp1.ne']
  rw [layer μ p hp0]
  calc
    _ ≤ ENNReal.ofReal p *
        ∫⁻ a in Ioi 0, ν {ω | a ≤ M ω} * ENNReal.ofReal (a ^ (p - 1 - 1)) :=
      mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hstep) _
    _ = _ := by
      rw [hcoeff, mul_assoc, ← layer ν (p - 1) hp1,
        lintegral_withDensity_eq_lintegral_mul μ hY (hM.ennreal_ofReal.pow_const _)]
      rfl

/-- For a bounded maximum the moment is finite, so the factor from Hölder can be cancelled. -/
private lemma bounded_moment_le [IsFiniteMeasure μ] {M : Ω → ℝ} {Y : Ω → ℝ≥0∞}
    (hM : Measurable M) (h0 : ∀ ω, 0 ≤ M ω) {K : ℝ} (hK : ∀ ω, M ω ≤ K)
    (hY : Measurable Y) {p : ℝ} (hp : 1 < p)
    (htail : ∀ a : ℝ, 0 < a → ENNReal.ofReal a * μ {ω | a ≤ M ω} ≤
      μ.withDensity Y {ω | a ≤ M ω}) :
    ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, Y ω ^ p ∂μ := by
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  let S := ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂μ
  let T := ∫⁻ ω, Y ω ^ p ∂μ
  change S ≤ ENNReal.ofReal (q ^ p) * T
  rcases eq_or_ne S 0 with hS | hS
  · simp [hS]
  have hfin : S ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := μ) (fun ω ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hK ω)) hpq.nonneg))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  have hpow (ω : Ω) : (ENNReal.ofReal (M ω) ^ (p - 1)) ^ q = ENNReal.ofReal (M ω) ^ p := by
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp [q]
    field_simp
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hY.aemeasurable
    (hM.ennreal_ofReal.pow_const (p - 1)).aemeasurable
  simp only [Pi.mul_apply, hpow] at hh
  have hmain : S ≤ ENNReal.ofReal q * (T ^ (1 / p) * S ^ (1 / q)) :=
    (moment_le_mixed hM h0 hY hp htail).trans (mul_le_mul_right hh _)
  have hroot : S ^ (1 / p) ≤ ENNReal.ofReal q * T ^ (1 / p) := by
    have hq : 0 < 1 / q := one_div_pos.mpr hpq.symm.pos
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS) hfin).ne'
      (ENNReal.rpow_ne_top_of_nonneg hq.le hfin)).mp
    rw [← ENNReal.rpow_add _ _ hS hfin, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one, mul_assoc]
    simpa only [one_div] using hmain
  have h := ENNReal.rpow_le_rpow hroot hpq.nonneg
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hpq.symm.nonneg hpq.nonneg] at h

-- A finite horizon does not imply a finite p-th moment. Cap the maximum, apply the
-- weighted tail estimate, then let the cap increase independently of the time horizon.
private lemma doob_nonneg_rpow [IsProbabilityMeasure μ] (hf : Submartingale f ℱ μ)
    (h0 : ∀ i ω, 0 ≤ f i ω) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    let M := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f
    ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (f n ω) ^ p ∂μ := by
  intro M
  have hm (i) := ((hf.stronglyMeasurable i).mono (ℱ.le i)).measurable
  have hM : Measurable M := Finset.measurable_sup' _ (fun i _ ↦ hm i)
  have hM0 (ω : Ω) : 0 ≤ M ω := (h0 n ω).trans
    (Finset.le_sup' f (Finset.mem_range_succ_iff.mpr le_rfl) ω)
  let B (k : ℕ) (ω : Ω) := min (M ω) (k : ℝ)
  have hB (k : ℕ) : Measurable (B k) := hM.min measurable_const
  have htail {a : ℝ} (ha : 0 < a) : ENNReal.ofReal a * μ {ω | a ≤ M ω} ≤
      μ.withDensity (fun ω ↦ ENNReal.ofReal (f n ω)) {ω | a ≤ M ω} := by
    let ε : ℝ≥0 := ⟨a, ha.le⟩
    have hw := maximal_ineq hf h0 (ε := ε) n
    rw [withDensity_apply _ (measurableSet_le measurable_const hM),
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable n).integrableOn (.of_forall (h0 n))]
    have hε : (ε : ℝ) = a := rfl
    simpa only [M, Finset.sup'_apply, ← ENNReal.ofReal_coe_nnreal (p := ε), hε] using hw
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hb (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (B k ω) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (f n ω) ^ p ∂μ := by
    apply bounded_moment_le (hB k) (fun ω ↦ le_min (hM0 ω) (Nat.cast_nonneg k))
      (fun ω ↦ min_le_right _ _) (hm n).ennreal_ofReal hp
    intro a ha
    by_cases hak : a ≤ k
    · simpa only [B, le_min_iff, hak, and_true] using htail ha
    · simp [B, le_min_iff, hak]
  have hsup (ω : Ω) : ENNReal.ofReal (M ω) ≤ ⨆ k, ENNReal.ofReal (B k ω) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (M ω)
    exact le_iSup_of_le k (ENNReal.ofReal_le_ofReal (le_min le_rfl hk))
  calc
    _ ≤ ∫⁻ ω, (⨆ k, ENNReal.ofReal (B k ω)) ^ p ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsup ω) hp0.le
    _ = ⨆ k, ∫⁻ ω, ENNReal.ofReal (B k ω) ^ p ∂μ := by
      simp_rw [ENNReal.iSup_rpow_of_pos hp0]
      exact lintegral_iSup (fun k ↦ (hB k).ennreal_ofReal.pow_const p) (fun i j hij ω ↦
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))
          hp0.le)
    _ ≤ _ := iSup_le hb

/-- **Doob's $L^p$ maximal inequality for submartingales.** For a real submartingale $X$ on a
probability space, let $M_n=\max_{0\le k\le n} X_k^+$. At every finite horizon $n$ and real
exponent $p>1$, $\mathbb E[M_n^p]\le (p/(p-1))^p\mathbb E[(X_n^+)^p]$, with expectations in
$[0,\infty]$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §4.4,
[Theorem 4.4.4, p. 236](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=244). -/
theorem Submartingale.doob_lp_maximal_ineq [IsProbabilityMeasure μ] (hf : Submartingale f ℱ μ)
    {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ (f k ω)⁺)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal ((f n ω)⁺) ^ p ∂μ := by
  have hpos : Submartingale (fun i ω ↦ (f i ω)⁺) ℱ μ := hf.pos
  simpa only [Finset.sup'_apply] using doob_nonneg_rpow hpos (fun i ω ↦ posPart_nonneg _) hp n

/-- **Doob's $L^p$ maximal inequality for martingales.** For a real martingale $Y$ on a
probability space, let $Y_n^*=\max_{0\le k\le n}|Y_k|$. For every $n\ge 0$ and real $p>1$,
$\mathbb E[(Y_n^*)^p]\le(p/(p-1))^p\mathbb E[|Y_n|^p]$ as an inequality in $[0,\infty]$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §4.4,
[Theorem 4.4.4, p. 236](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=244). -/
theorem Martingale.doob_lp_maximal_ineq [IsProbabilityMeasure μ] (hf : Martingale f ℱ μ)
    {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ |f k ω|)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal |f n ω| ^ p ∂μ := by
  simpa only [Finset.sup'_apply] using doob_nonneg_rpow hf.submartingale_abs
    (fun i ω ↦ abs_nonneg _) hp n

/-- **Doob's L² maximal inequality, finite horizon.** Let $\mu$ be a probability measure and let
$(f_k)_{k \in \mathbb{N}}$ be a real-valued martingale with respect to a filtration
$(\mathcal{F}_k)$ and $\mu$ such that every $f_k$ is in $L^2(\mu)$. Then for every
$n \in \mathbb{N}$, $\int (\max_{k \le n} |f_k|)^2 \, d\mu \le 4 \int f_n^2 \, d\mu$. -/
theorem Martingale.doob_sq_maximal_ineq [IsProbabilityMeasure μ] (hmart : Martingale f ℱ μ)
    (hL2 : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, (f n ω) ^ 2 ∂μ := by
  let M (ω : Ω) := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ |f k ω|
  have h := hmart.doob_lp_maximal_ineq (p := 2) (by norm_num) n
  have hM (ω) : ENNReal.ofReal (M ω) ^ (2 : ℝ) = ENNReal.ofReal (M ω ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (runningMax_nonneg n ω)]
  have hY (ω) : ENNReal.ofReal |f n ω| ^ (2 : ℝ) = ENNReal.ofReal (f n ω ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  change ∫⁻ ω, ENNReal.ofReal (M ω) ^ (2 : ℝ) ∂μ ≤ _ at h
  simp_rw [hM, hY] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_runningMax hmart hL2 n).integrable_sq
    (.of_forall fun ω ↦ sq_nonneg (M ω)),
    ← ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq
      (.of_forall fun ω ↦ sq_nonneg _)] at h
  norm_num [Real.rpow_two] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] using h)

/-- **Predictable quadratic variation.** Let $\mu$ be a measure on $\Omega$, let
$(\mathcal{F}_k)_{k \in \mathbb{N}}$ be a filtration and let $(f_k)_{k \in \mathbb{N}}$ be a
real-valued process. The predictable quadratic variation of $f$ with respect to
$(\mathcal{F}_k)$ and $\mu$ is the process defined pointwise by
$A_n(\omega) = \sum_{k=0}^{n-1} \mathbb{E}_\mu[(f_{k+1} - f_k)^2 \mid \mathcal{F}_k](\omega)$,
so $A_0 = 0$. For a square-integrable martingale this is the predictable part of $f^2$ in Doob's
decomposition. -/
noncomputable def predictableQuadraticVariation (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range n).sum (fun k =>
    (μ[(fun ω' => (f (k + 1) ω' - f k ω') ^ 2) | ℱ k]) ω)

/-- The predictable quadratic variation is integrable. -/
private theorem integrable_predictableQuadraticVariation [IsProbabilityMeasure μ]
    (n : ℕ) :
    Integrable (predictableQuadraticVariation μ ℱ f n) μ := by
  have h : Integrable (fun ω => ∑ k ∈ Finset.range n,
      (μ[(fun ω' => (f (k + 1) ω' - f k ω') ^ 2) | ℱ k]) ω) μ :=
    integrable_finsetSum _ (fun k _ => integrable_condExp)
  have hEq : predictableQuadraticVariation μ ℱ f n =
      fun ω => ∑ k ∈ Finset.range n,
        (μ[(fun ω' => (f (k + 1) ω' - f k ω') ^ 2) | ℱ k]) ω := by
    funext ω
    simp [predictableQuadraticVariation]
  rw [hEq]
  exact h

/-- The predictable quadratic variation is almost everywhere nonnegative:
each summand is a conditional expectation of a square. -/
private theorem predictableQuadraticVariation_nonneg [IsProbabilityMeasure μ]
    (n : ℕ) :
    0 ≤ᵐ[μ] predictableQuadraticVariation μ ℱ f n := by
  have hall : ∀ᵐ ω ∂μ, ∀ k, 0 ≤
      (μ[(fun ω' => (f (k + 1) ω' - f k ω') ^ 2) | ℱ k]) ω :=
    ae_all_iff.mpr fun k =>
      condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
  filter_upwards [hall] with ω hω
  simp only [predictableQuadraticVariation]
  exact Finset.sum_nonneg fun k _ => hω k

/-- Orthogonality of a martingale increment against the current value:
`∫ f_{k+1} * f_k = ∫ f_k²`, since `E[f_{k+1} | ℱ_k] = f_k` a.e. -/
private theorem Martingale.integral_mul_succ_eq [IsProbabilityMeasure μ]
    (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ) (k : ℕ) :
    ∫ ω, f (k + 1) ω * f k ω ∂μ = ∫ ω, (f k ω) ^ 2 ∂μ := by
  have hprod_int : Integrable (f (k + 1) * f k) μ :=
    (hL2 (k + 1)).integrable_mul (hL2 k)
  have hcond : μ[(fun ω => f (k + 1) ω * f k ω) | ℱ k] =ᵐ[μ] fun ω => (f k ω) ^ 2 := by
    calc μ[(fun ω => f (k + 1) ω * f k ω) | ℱ k]
        =ᵐ[μ] μ[f (k + 1) | ℱ k] * f k :=
          condExp_mul_of_stronglyMeasurable_right (hmart.stronglyMeasurable k)
            hprod_int (hmart.integrable (k + 1))
      _ =ᵐ[μ] f k * f k :=
          (hmart.condExp_ae_eq (Nat.le_succ k)).mul (EventuallyEq.refl (ae μ) (f k))
      _ =ᵐ[μ] fun ω => (f k ω) ^ 2 := by
          filter_upwards with ω
          simp [Pi.mul_apply, pow_two]
  calc ∫ ω, f (k + 1) ω * f k ω ∂μ
      = ∫ ω, μ[(fun ω => f (k + 1) ω * f k ω) | ℱ k] ω ∂μ :=
        (integral_condExp (ℱ.le k)).symm
    _ = ∫ ω, (f k ω) ^ 2 ∂μ := integral_congr_ae hcond

/-- **Expectation of the predictable quadratic variation.** Let $\mu$ be a probability measure
and let $(f_k)_{k \in \mathbb{N}}$ be a real-valued martingale with respect to a filtration
$(\mathcal{F}_k)$ and $\mu$ such that every $f_k$ is in $L^2(\mu)$, and let $A_n$ be its
predictable quadratic variation. Then for every $n \in \mathbb{N}$,
$\int A_n \, d\mu = \int f_n^2 \, d\mu - \int f_0^2 \, d\mu$.

The proof telescopes, using the orthogonality of martingale increments. -/
theorem Martingale.integral_predictableQuadraticVariation [IsProbabilityMeasure μ]
    (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    ∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ =
      ∫ ω, (f n ω) ^ 2 ∂μ - ∫ ω, (f 0 ω) ^ 2 ∂μ := by
  have hsum : ∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω, (f (k + 1) ω - f k ω) ^ 2 ∂μ := by
    simp only [predictableQuadraticVariation]
    rw [integral_finsetSum _ (fun k _ => integrable_condExp)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_condExp (ℱ.le k)]
  have hdiff : ∀ k, ∫ ω, (f (k + 1) ω - f k ω) ^ 2 ∂μ =
      ∫ ω, (f (k + 1) ω) ^ 2 ∂μ - ∫ ω, (f k ω) ^ 2 ∂μ := by
    intro k
    have h1 : Integrable (fun ω => (f (k + 1) ω) ^ 2) μ := (hL2 _).integrable_sq
    have h2 : Integrable (fun ω => (f k ω) ^ 2) μ := (hL2 _).integrable_sq
    have hprod_int : Integrable (fun ω => f (k + 1) ω * f k ω) μ :=
      (hL2 (k + 1)).integrable_mul (hL2 k)
    have hprod2_int : Integrable (fun ω => 2 * (f (k + 1) ω * f k ω)) μ :=
      hprod_int.const_mul 2
    have hA : Integrable (fun ω =>
        (f (k + 1) ω) ^ 2 - 2 * (f (k + 1) ω * f k ω)) μ :=
      h1.sub hprod2_int
    calc ∫ ω, (f (k + 1) ω - f k ω) ^ 2 ∂μ
        = ∫ ω, ((f (k + 1) ω) ^ 2 - 2 * (f (k + 1) ω * f k ω) + (f k ω) ^ 2) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
      _ = (∫ ω, (f (k + 1) ω) ^ 2 ∂μ - ∫ ω, 2 * (f (k + 1) ω * f k ω) ∂μ) +
            ∫ ω, (f k ω) ^ 2 ∂μ := by
          rw [integral_add hA h2, integral_sub h1 hprod2_int]
      _ = ∫ ω, (f (k + 1) ω) ^ 2 ∂μ - ∫ ω, (f k ω) ^ 2 ∂μ := by
          rw [integral_const_mul, hmart.integral_mul_succ_eq hL2 k]
          ring
  rw [hsum, Finset.sum_congr rfl (fun k _ => hdiff k)]
  exact Finset.sum_range_sub (fun k => ∫ ω, (f k ω) ^ 2 ∂μ) n

/-- **Doob's L² maximal inequality in terms of the predictable quadratic
variation, finite horizon.** Let $\mu$ be a probability measure and let $(f_k)_{k \in \mathbb{N}}$
be a real-valued martingale with respect to a filtration $(\mathcal{F}_k)$ and $\mu$ such that
every $f_k$ is in $L^2(\mu)$ and $f_0 = 0$ almost everywhere, and let $A_n$ be its predictable
quadratic variation. Then for every $n \in \mathbb{N}$,
$\int (\max_{k \le n} |f_k|)^2 \, d\mu \le 4 \int A_n \, d\mu$. -/
theorem Martingale.doob_sq_maximal_ineq_predictableQuadraticVariation
    [IsProbabilityMeasure μ] (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ)
    (hf0 : f 0 =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ := by
  have hf0int : ∫ ω, (f 0 ω) ^ 2 ∂μ = 0 := by
    have h : (fun ω => (f 0 ω) ^ 2) =ᵐ[μ] (0 : Ω → ℝ) := hf0.mono fun ω hω => by simp [hω]
    rw [integral_congr_ae h]
    simp
  have hEq : ∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ =
      ∫ ω, (f n ω) ^ 2 ∂μ := by
    rw [hmart.integral_predictableQuadraticVariation hL2 n, hf0int, sub_zero]
  rw [hEq]
  exact hmart.doob_sq_maximal_ineq hL2 n

/-- **Doob's L² maximal inequality, infinite horizon.** Let $\mu$ be a probability measure, let
$(f_n)_{n \in \mathbb{N}}$ be a real-valued martingale with respect to a filtration
$(\mathcal{F}_n)$ and $\mu$ such that every $f_n$ is in $L^2(\mu)$ and $f_0 = 0$ almost
everywhere, and let $A_n$ be its predictable quadratic variation. Then
$\int \sup_n |f_n|^2 \, d\mu \le 4 \int \sup_n \max(A_n, 0) \, d\mu$, where both integrals are
of $[0, \infty]$-valued functions and may be infinite.

Since each $A_n$ is nonnegative almost everywhere, the right side is $4\,\mathbb{E}[A_\infty]$
with $A_\infty = \sup_n A_n$. -/
theorem Martingale.doob_sq_maximal_ineq_iSup [IsProbabilityMeasure μ]
    (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ) (hf0 : f 0 =ᵐ[μ] 0) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (|f n ω| ^ 2) ∂μ ≤
      4 * ∫⁻ ω, ⨆ n, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ := by
  -- Per-`n` bound in `∫⁻ ofReal` form.
  have hfin_enr : ∀ n, ∫⁻ ω, ENNReal.ofReal (
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => |f k ω|) ^ 2) ∂μ ≤
      4 * ∫⁻ ω, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ := by
    intro n
    have hB := hmart.doob_sq_maximal_ineq_predictableQuadraticVariation hL2 hf0 n
    have hM_int : Integrable (fun ω =>
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => |f k ω|) ^ 2) μ :=
      (memLp_runningMax hmart hL2 n).integrable_sq
    have hA_int : Integrable (predictableQuadraticVariation μ ℱ f n) μ :=
      integrable_predictableQuadraticVariation n
    have hA_nn : 0 ≤ᵐ[μ] predictableQuadraticVariation μ ℱ f n :=
      predictableQuadraticVariation_nonneg n
    have h1 : ENNReal.ofReal (∫ ω,
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => |f k ω|) ^ 2 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (
          ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            fun k => |f k ω|) ^ 2) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hM_int
        (Eventually.of_forall fun ω => sq_nonneg _)
    have h2 : ENNReal.ofReal (∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hA_int hA_nn
    calc ∫⁻ ω, ENNReal.ofReal (
          ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            fun k => |f k ω|) ^ 2) ∂μ
        = ENNReal.ofReal (∫ ω,
            ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              fun k => |f k ω|) ^ 2 ∂μ) := h1.symm
      _ ≤ ENNReal.ofReal (4 * ∫ ω, predictableQuadraticVariation μ ℱ f n ω ∂μ) :=
          ENNReal.ofReal_le_ofReal hB
      _ = 4 * ∫⁻ ω, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), h2]
          norm_num
  -- The pointwise supremum of the `|f n|²` is the supremum of the running maxima.
  have hsup_eq : ∀ ω, ⨆ n, ENNReal.ofReal (|f n ω| ^ 2) =
      ⨆ n, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k => |f k ω|) ^ 2) := by
    intro ω
    apply le_antisymm
    · apply iSup_le
      intro n
      apply le_iSup_of_le n
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    · apply iSup_le
      intro n
      rw [sup'_sq (Finset.range (n + 1)) (fun k => |f k ω|) Finset.nonempty_range_add_one
        (fun k _ => abs_nonneg _), ofReal_sup']
      exact Finset.sup'_le Finset.nonempty_range_add_one
        (fun k => ENNReal.ofReal (|f k ω| ^ 2)) fun k hk =>
        le_iSup (fun m => ENNReal.ofReal (|f m ω| ^ 2)) k
  calc ∫⁻ ω, ⨆ n, ENNReal.ofReal (|f n ω| ^ 2) ∂μ
      = ∫⁻ ω, ⨆ n, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => |f k ω|) ^ 2) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards with ω
        exact hsup_eq ω
    _ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => |f k ω|) ^ 2) ∂μ := by
        apply lintegral_iSup'
        · intro n
          exact (ENNReal.measurable_ofReal.comp
            ((measurable_runningMax hmart n).pow_const 2)).aemeasurable
        · apply Eventually.of_forall
          intro ω i j hij
          apply ENNReal.ofReal_le_ofReal
          apply pow_le_pow_left₀ (runningMax_nonneg i ω)
          exact Finset.sup'_mono (fun k => |f k ω|)
            (Finset.range_subset_range.mpr (Nat.succ_le_succ hij))
            Finset.nonempty_range_add_one
    _ ≤ ⨆ n, (4 * ∫⁻ ω, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ) :=
        iSup_mono fun n => hfin_enr n
    _ = 4 * ⨆ n, ∫⁻ ω, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ :=
        (ENNReal.mul_iSup 4 _).symm
    _ ≤ 4 * ∫⁻ ω, ⨆ n, ENNReal.ofReal (predictableQuadraticVariation μ ℱ f n ω) ∂μ :=
        mul_le_mul_of_nonneg_left (iSup_lintegral_le _) (by norm_num)

end MeasureTheory
