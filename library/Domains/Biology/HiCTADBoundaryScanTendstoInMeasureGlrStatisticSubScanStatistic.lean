/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCTADBoundaryScan
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic equivalence of the negative binomial GLR and the scan statistic

This module proves `tendstoInMeasure_glrStatistic_sub_scanStatistic`: for independent negative
binomial counts with size `r > 0` and mean `μ₀ > 0`, and boundaries `m n` with `m n / n → t`,
`0 < t < 1`, the difference `GLR_{NB,m n} - Z_{m n}` tends to `0` in probability, where `Z_{m n}`
uses the null variance `σ₀² = μ₀ + μ₀² / r`.

The proof writes the profile log-likelihood of a block of `N` counts with sum `S` as `N F(S / N)`
with `F(x) = x log (x / (r + x)) + r log (r / (r + x))`, and expands `F` to second order around
`μ₀`. The constant and linear terms cancel over the partition of the triangle, and the quadratic
terms add up exactly to `Z_m`. The cubic remainder of each block is at most a constant times
`|S - N μ₀|³ / N²`, and Chebyshev's inequality for the centred block sums, whose variance is
`N σ₀²`, makes the sum of the remainders small in probability.

## References

* H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, *Deciphering hierarchical organization of
  topologically associated domains through change-point testing*, BMC Bioinformatics 22 (2021),
  183, Methods, Theorem 1 and display (1) (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.HiCTADBoundaryScanWanted

open Domains.Biology.Omics.HiCTADBoundaryScan

section Helpers

open Real MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE

/-- Third-order bound for `b log (b / a)` around `b = a`. -/
private theorem abs_mul_log_div_sub_le {a b : ℝ} (ha : 0 < a) (hb : |b - a| ≤ a / 2) :
    |b * log (b / a) - (b - a) - (b - a) ^ 2 / (2 * a)| ≤ 4 * |b - a| ^ 3 / a ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = a * (1 + u) := ⟨(b - a) / a, by field_simp; ring⟩
  have hsub : a * (1 + u) - a = a * u := by ring
  rw [hsub] at hb ⊢
  rw [abs_mul, abs_of_pos ha] at hb ⊢
  have hu : |u| ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) ha
  have hdiv : a * (1 + u) / a = 1 + u := by field_simp
  rw [hdiv]
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at h
  have e : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 + u) =
      log (1 + u) - (u - u ^ 2 / 2) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [e] at h
  have hρ : |log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
    refine h.trans ?_
    rw [show |u| ^ (2 + 1) = |u| ^ 3 by norm_num, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg u) 3) (by linarith : (0 : ℝ) ≤ 1 - 2 * |u|)]
  have h1u : |1 + u| ≤ 3 / 2 := by
    rw [abs_le] at hu ⊢
    constructor <;> linarith
  have key : a * (1 + u) * log (1 + u) - a * u - (a * u) ^ 2 / (2 * a) =
      a * ((1 + u) * (log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2) := by
    field_simp
    ring
  have hin : |(1 + u) * (log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2| ≤ 4 * |u| ^ 3 := by
    calc _ ≤ |(1 + u) * (log (1 + u) - (u - u ^ 2 / 2))| + |u ^ 3 / 2| := abs_sub _ _
      _ = |1 + u| * |log (1 + u) - (u - u ^ 2 / 2)| + |u| ^ 3 / 2 := by
        rw [abs_mul, abs_div, abs_pow]
        norm_num
      _ ≤ 3 / 2 * (2 * |u| ^ 3) + |u| ^ 3 / 2 := by gcongr
      _ ≤ 4 * |u| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg u) 3]
  rw [key, abs_mul, abs_of_pos ha]
  calc a * |(1 + u) * (log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2| ≤ a * (4 * |u| ^ 3) := by
        gcongr
    _ = 4 * (a * |u|) ^ 3 / a ^ 2 := by
        field_simp

/-- The profile log-likelihood per count, as a function of the block mean. -/
private noncomputable def nbF (r x : ℝ) : ℝ :=
  x * log (x / (r + x)) + r * log (r / (r + x))

/-- The remainder of the second-order expansion of `nbF r` around `μ₀`. -/
private noncomputable def nbRem (r μ₀ y : ℝ) : ℝ :=
  nbF r y - nbF r μ₀ - log (μ₀ / (r + μ₀)) * (y - μ₀) - (y - μ₀) ^ 2 / (2 * (μ₀ + μ₀ ^ 2 / r))

private theorem nbProfileLogLik_eq_mul {r N : ℝ} (hN : N ≠ 0) (S : ℝ) :
    nbProfileLogLik r N S = N * nbF r (S / N) := by
  unfold nbProfileLogLik nbBlockLogLik nbF
  have h : N * (S / N) = S := by field_simp
  rw [mul_add, ← mul_assoc, h]
  ring

private theorem nbRem_eq {r μ₀ x : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) (hx : 0 < x) :
    nbRem r μ₀ x =
      (x * log (x / μ₀) - (x - μ₀) - (x - μ₀) ^ 2 / (2 * μ₀)) -
        ((r + x) * log ((r + x) / (r + μ₀)) - (r + x - (r + μ₀)) -
          (r + x - (r + μ₀)) ^ 2 / (2 * (r + μ₀))) := by
  unfold nbRem nbF
  have h1 : r + x ≠ 0 := by linarith
  have h2 : r + μ₀ ≠ 0 := by linarith
  rw [log_div hx.ne' h1, log_div hr.ne' h1, log_div hμ₀.ne' h2, log_div hr.ne' h2,
    log_div hx.ne' hμ₀.ne', log_div h1 h2,
    show μ₀ + μ₀ ^ 2 / r = μ₀ * (r + μ₀) / r by field_simp]
  field_simp
  ring

private theorem abs_nbRem_le {r μ₀ x : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀)
    (hx : |x - μ₀| ≤ μ₀ / 2) : |nbRem r μ₀ x| ≤ 8 * |x - μ₀| ^ 3 / μ₀ ^ 2 := by
  have hx0 : 0 < x := by
    have := (abs_le.mp hx).1
    linarith
  rw [nbRem_eq hr hμ₀ hx0]
  have e : r + x - (r + μ₀) = x - μ₀ := by ring
  have h1 := abs_mul_log_div_sub_le hμ₀ hx
  have h2 := abs_mul_log_div_sub_le (a := r + μ₀) (b := r + x) (by linarith)
    (by rw [e]; linarith)
  have h3 : 4 * |r + x - (r + μ₀)| ^ 3 / (r + μ₀) ^ 2 ≤ 4 * |x - μ₀| ^ 3 / μ₀ ^ 2 := by
    rw [e]
    gcongr
    linarith
  calc _ ≤ |x * log (x / μ₀) - (x - μ₀) - (x - μ₀) ^ 2 / (2 * μ₀)| +
        |(r + x) * log ((r + x) / (r + μ₀)) - (r + x - (r + μ₀)) -
          (r + x - (r + μ₀)) ^ 2 / (2 * (r + μ₀))| := abs_sub _ _
    _ ≤ 4 * |x - μ₀| ^ 3 / μ₀ ^ 2 + 4 * |x - μ₀| ^ 3 / μ₀ ^ 2 := by linarith
    _ = 8 * |x - μ₀| ^ 3 / μ₀ ^ 2 := by ring

/-- The remainder of one block is small when its centred sum is small. -/
private theorem abs_mul_nbRem_le {r μ₀ η M N S : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) (hη : 0 < η)
    (hημ : η ≤ μ₀ / 2) (hN : 0 < N) (hT : (S - N * μ₀) ^ 2 < M * N) (hM : M ≤ η ^ 2 * N) :
    |N * nbRem r μ₀ (S / N)| ≤ 8 * η * M / μ₀ ^ 2 := by
  have hTη : |S - N * μ₀| < η * N := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    calc (S - N * μ₀) ^ 2 < M * N := hT
      _ ≤ η ^ 2 * N * N := by gcongr
      _ = (η * N) ^ 2 := by ring
  have hy : S / N - μ₀ = (S - N * μ₀) / N := by field_simp
  have hyabs : |S / N - μ₀| = |S - N * μ₀| / N := by rw [hy, abs_div, abs_of_pos hN]
  have hyη : |S / N - μ₀| ≤ μ₀ / 2 := by
    rw [hyabs, div_le_iff₀ hN]
    nlinarith
  have hT2 : |S - N * μ₀| ^ 2 ≤ M * N := by rw [sq_abs]; exact hT.le
  rw [abs_mul, abs_of_pos hN]
  calc N * |nbRem r μ₀ (S / N)| ≤ N * (8 * |S / N - μ₀| ^ 3 / μ₀ ^ 2) := by
        gcongr
        exact abs_nbRem_le hr hμ₀ hyη
    _ = 8 * |S - N * μ₀| * |S - N * μ₀| ^ 2 / (N ^ 2 * μ₀ ^ 2) := by
        rw [hyabs]
        field_simp
    _ ≤ 8 * (η * N) * (M * N) / (N ^ 2 * μ₀ ^ 2) := by gcongr
    _ = 8 * η * M / μ₀ ^ 2 := by
        field_simp

/-- The difference `GLR - Z` is the sum of the block remainders. -/
private theorem glrStatistic_sub_scanStatistic_eq (r μ₀ : ℝ) (x : ℕ × ℕ → ℝ) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) :
    glrStatistic r x n m - scanStatistic x n m (μ₀ + μ₀ ^ 2 / r) =
      (firstDomain n m).card *
          nbRem r μ₀ (blockSum x (firstDomain n m) / (firstDomain n m).card) +
        (secondDomain n m).card *
          nbRem r μ₀ (blockSum x (secondDomain n m) / (secondDomain n m).card) +
        (crossRect n m).card *
          nbRem r μ₀ (blockSum x (crossRect n m) / (crossRect n m).card) -
        (upperTriangle n).card *
          nbRem r μ₀ (blockSum x (upperTriangle n) / (upperTriangle n).card) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have ha : (0 : ℝ) < (firstDomain n m).card := by
    rw [card_firstDomain hmn.le]
    positivity
  have hb : (0 : ℝ) < (secondDomain n m).card := by
    rw [card_secondDomain hmn.le]
    have : (0 : ℝ) < n - m := by linarith
    positivity
  have hc : (0 : ℝ) < (crossRect n m).card := by
    rw [card_crossRect hmn.le]
    have : (0 : ℝ) < n - m := by linarith
    positivity
  have hN : (0 : ℝ) < (upperTriangle n).card := by
    rw [card_upperTriangle]
    have : (0 : ℝ) < n := by linarith
    positivity
  rw [scanStatistic_eq x hm hmn]
  unfold glrStatistic nbRem
  rw [nbProfileLogLik_eq_mul ha.ne', nbProfileLogLik_eq_mul hb.ne', nbProfileLogLik_eq_mul hc.ne',
    nbProfileLogLik_eq_mul hN.ne']
  have hNe := card_upperTriangle_eq_add n m
  rw [hNe] at hN ⊢
  rw [blockSum_upperTriangle x n m]
  generalize ((firstDomain n m).card : ℝ) = a at ha hN ⊢
  generalize ((secondDomain n m).card : ℝ) = b at hb hN ⊢
  generalize ((crossRect n m).card : ℝ) = c at hc hN ⊢
  generalize blockSum x (firstDomain n m) = S₁
  generalize blockSum x (secondDomain n m) = S₂
  generalize blockSum x (crossRect n m) = S₀
  generalize nbF r (S₁ / a) = F₁
  generalize nbF r (S₂ / b) = F₂
  generalize nbF r (S₀ / c) = F₀
  generalize nbF r ((S₁ + S₀ + S₂) / (a + c + b)) = F
  generalize nbF r μ₀ = G
  generalize log (μ₀ / (r + μ₀)) = L
  generalize μ₀ + μ₀ ^ 2 / r = σ
  rcases eq_or_ne σ 0 with h | h
  · subst h
    simp only [mul_zero, div_zero, sub_zero]
    field_simp
    ring
  · field_simp
    ring

/-- Chebyshev's inequality for a centred block sum of the counts. -/
private theorem measure_le_abs_blockSum_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r μ₀ : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) (X : ℕ × ℕ → Ω → ℕ)
    (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) (negBinomialMeasure r μ₀) P) (s : Finset (ℕ × ℕ)) {c : ℝ}
    (hc : 0 < c) :
    P {ω | c ≤ |blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀|} ≤
      ENNReal.ofReal (s.card * (μ₀ + μ₀ ^ 2 / r) / c ^ 2) := by
  set Y : ℕ × ℕ → Ω → ℝ := fun p ω => (X p ω : ℝ) with hYdef
  have hYm : ∀ p, Measurable (Y p) := fun p => measurable_from_nat.comp (hX p)
  have hint := integrable_and_integral_negBinomialMeasure_of_hasSum hr hμ₀.le
    (fun k => sq_nonneg (k : ℝ)) (hasSum_sq_negBinomialReal hr hμ₀.le)
  have hsq : ∀ p, Integrable (fun ω => Y p ω ^ 2) P := fun p =>
    (hlaw p).integrable_comp hint.1
  have hL2 : ∀ p, MemLp (Y p) 2 P := fun p =>
    (memLp_two_iff_integrable_sq (hYm p).aestronglyMeasurable).mpr (hsq p)
  have hmean : ∀ p, P[Y p] = μ₀ := fun p => by
    have := (hlaw p).integral_comp (f := fun k : ℕ => (k : ℝ))
      measurable_from_nat.aestronglyMeasurable
    rw [integral_negBinomialMeasure hr hμ₀.le] at this
    exact this
  have hmean2 : ∀ p, P[Y p ^ 2] = μ₀ + μ₀ ^ 2 / r + μ₀ ^ 2 := fun p => by
    have := (hlaw p).integral_comp (f := fun k : ℕ => (k : ℝ) ^ 2)
      measurable_from_nat.aestronglyMeasurable
    rw [hint.2] at this
    exact this
  have hvar : ∀ p, variance (Y p) P = μ₀ + μ₀ ^ 2 / r := fun p => by
    rw [variance_eq_sub (hL2 p), hmean2 p, hmean p]
    ring
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ (k : ℕ) => (k : ℝ)) (fun _ => measurable_from_nat)
  set Z : Ω → ℝ := ∑ p ∈ s, Y p with hZdef
  have hZ : MemLp Z 2 P := memLp_finsetSum' s fun p _ => hL2 p
  have hZmean : P[Z] = s.card * μ₀ := by
    have hZf : Z = fun ω => ∑ p ∈ s, Y p ω := by
      rw [hZdef]
      ext ω
      exact Finset.sum_apply ω s Y
    rw [hZf, integral_finsetSum s fun p _ => (hL2 p).integrable one_le_two]
    simp [hmean]
  have hZvar : variance Z P = s.card * (μ₀ + μ₀ ^ 2 / r) := by
    rw [hZdef, IndepFun.variance_sum (fun p _ => hL2 p)
      (fun i _ j _ hij => hindY.indepFun hij)]
    simp only [hvar, Finset.sum_const, nsmul_eq_mul]
  have hset : {ω | c ≤ |blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀|} =
      {ω | c ≤ |Z ω - P[Z]|} := by
    rw [hZmean]
    ext ω
    simp [Z, Y, blockSum, Finset.sum_apply]
  rw [hset, ← hZvar]
  exact meas_ge_le_variance_div_sq hZ hc

/-- Eventually the boundary is interior and every region has at least `K` cells. -/
private theorem eventually_card_ge {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) (K : ℝ) :
    ∀ᶠ n in atTop, 0 < m n ∧ m n < n ∧ K ≤ (firstDomain n (m n)).card ∧
      K ≤ (secondDomain n (m n)).card ∧ K ≤ (crossRect n (m n)).card ∧
      K ≤ (upperTriangle n).card := by
  have hA := (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by linarith : (0 : ℝ) < t / 2)).eventually_ge_atTop K
  have hB := (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by linarith : (0 : ℝ) < (1 - t) / 2)).eventually_ge_atTop K
  filter_upwards [hm.eventually (lt_mem_nhds (by linarith : t / 2 < t)),
    hm.eventually (gt_mem_nhds (by linarith : t < (1 + t) / 2)), eventually_gt_atTop 0,
    hA, hB] with n h0 h1 hn hKA hKB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at h0
  rw [div_lt_iff₀ hn'] at h1
  have hm0 : (0 : ℝ) < m n := by nlinarith
  have hmn : (m n : ℝ) < n := by nlinarith
  have hm0' : 0 < m n := by exact_mod_cast hm0
  have hmn' : m n < n := by exact_mod_cast hmn
  have hm1 : (1 : ℝ) ≤ m n := by exact_mod_cast hm0'
  have hnm1 : (1 : ℝ) ≤ n - m n := by
    have : m n + 1 ≤ n := hmn'
    have : ((m n + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this
    linarith
  refine ⟨hm0', hmn', ?_, ?_, ?_, ?_⟩
  · rw [card_firstDomain hmn'.le]
    nlinarith
  · rw [card_secondDomain hmn'.le]
    nlinarith
  · rw [card_crossRect hmn'.le]
    nlinarith
  · rw [card_upperTriangle]
    nlinarith

end Helpers

/-- **Asymptotic equivalence of the negative binomial GLR and the scan statistic.** Let `P` be a
probability measure, `r > 0` a size, `μ₀ > 0` a mean and `0 < t < 1`. Let `X (i, j)`,
`(i, j) ∈ ℕ × ℕ`, be measurable, independent counts, each with the negative binomial law of size
`r` and mean `μ₀`. Let the boundaries `m n` satisfy `m n / n → t`. Then
`GLR_{NB,m n} - Z_{m n} → 0` in `P`-probability, where `Z_{m n}` uses the null variance
`σ₀² = μ₀ + μ₀² / r`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1 and display (1). -/
public theorem tendstoInMeasure_glrStatistic_sub_scanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r μ₀ t : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) (ht₀ : 0 < t) (ht₁ : t < 1)
    (X : ℕ × ℕ → Ω → ℕ) (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) (negBinomialMeasure r μ₀) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    TendstoInMeasure P
      (fun n ω => glrStatistic r (fun p => (X p ω : ℝ)) n (m n) -
        scanStatistic (fun p => (X p ω : ℝ)) n (m n) (μ₀ + μ₀ ^ 2 / r))
      atTop (fun _ => 0) := by
  have hσ : 0 < μ₀ + μ₀ ^ 2 / r := by positivity
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 4 * (μ₀ + μ₀ ^ 2 / r) / δ.toReal := ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMdef]
    positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (μ₀ / 2) (ε * μ₀ ^ 2 / (64 * M)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hημ : η ≤ μ₀ / 2 := hηdef ▸ min_le_left _ _
  have hηε : η ≤ ε * μ₀ ^ 2 / (64 * M) := hηdef ▸ min_le_right _ _
  have hfinal : 4 * (8 * η * M / μ₀ ^ 2) < ε := by
    have h1 : η * M ≤ ε * μ₀ ^ 2 / 64 := by
      calc η * M ≤ ε * μ₀ ^ 2 / (64 * M) * M := mul_le_mul_of_nonneg_right hηε hM.le
        _ = ε * μ₀ ^ 2 / 64 := by field_simp
    have hμ2 : 0 < μ₀ ^ 2 := by positivity
    calc 4 * (8 * η * M / μ₀ ^ 2) = 32 * (η * M) / μ₀ ^ 2 := by ring
      _ ≤ 32 * (ε * μ₀ ^ 2 / 64) / μ₀ ^ 2 := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have hprob : ∀ (s : Finset (ℕ × ℕ)), 0 < (s.card : ℝ) →
      P {ω | √(M * s.card) ≤ |blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀|} ≤
        ENNReal.ofReal (δ.toReal / 4) := by
    intro s hs
    have hMs : 0 < M * s.card := mul_pos hM hs
    refine (measure_le_abs_blockSum_sub_le P hr hμ₀ X hX hind hlaw s
      (Real.sqrt_pos.mpr hMs)).trans (le_of_eq ?_)
    rw [Real.sq_sqrt hMs.le, hMdef]
    congr 1
    field_simp
  filter_upwards [eventually_card_ge ht₀ ht₁ hm (M / η ^ 2)] with n hn
  obtain ⟨hm0, hmn, hK1, hK2, hK3, hK4⟩ := hn
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have hMN : ∀ N : ℝ, M / η ^ 2 ≤ N → M ≤ η ^ 2 * N := fun N h => by
    rw [div_le_iff₀ hη2] at h
    linarith
  have hpos : ∀ N : ℝ, M / η ^ 2 ≤ N → 0 < N := fun N h =>
    lt_of_lt_of_le (div_pos hM hη2) h
  obtain ⟨E, hEdef⟩ : ∃ E : Finset (ℕ × ℕ) → Set Ω, E = fun s =>
      {ω | √(M * s.card) ≤ |blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀|} := ⟨_, rfl⟩
  have hsub : {ω | ε ≤ dist (glrStatistic r (fun p => (X p ω : ℝ)) n (m n) -
        scanStatistic (fun p => (X p ω : ℝ)) n (m n) (μ₀ + μ₀ ^ 2 / r)) 0} ⊆
      E (firstDomain n (m n)) ∪ E (secondDomain n (m n)) ∪ E (crossRect n (m n)) ∪
        E (upperTriangle n) := by
    intro ω hω
    by_contra hnot
    subst hEdef
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    have hsq : ∀ s : Finset (ℕ × ℕ), 0 < (s.card : ℝ) →
        |blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀| < √(M * s.card) →
        (blockSum (fun p => (X p ω : ℝ)) s - s.card * μ₀) ^ 2 < M * s.card := by
      intro s _ h
      rw [← sq_abs]
      exact (Real.lt_sqrt (abs_nonneg _)).mp h
    have b1 := abs_mul_nbRem_le hr hμ₀ hη hημ (hpos _ hK1) (hsq _ (hpos _ hK1) h1) (hMN _ hK1)
    have b2 := abs_mul_nbRem_le hr hμ₀ hη hημ (hpos _ hK2) (hsq _ (hpos _ hK2) h2) (hMN _ hK2)
    have b3 := abs_mul_nbRem_le hr hμ₀ hη hημ (hpos _ hK3) (hsq _ (hpos _ hK3) h3) (hMN _ hK3)
    have b4 := abs_mul_nbRem_le hr hμ₀ hη hημ (hpos _ hK4) (hsq _ (hpos _ hK4) h4) (hMN _ hK4)
    rw [glrStatistic_sub_scanStatistic_eq r μ₀ _ hm0 hmn] at hω
    have key : ∀ A B C D : ℝ, |A + B + C - D| ≤ |A| + |B| + |C| + |D| := fun A B C D => by
      calc |A + B + C - D| ≤ |A + B + C| + |D| := abs_sub _ _
        _ ≤ |A| + |B| + |C| + |D| := by
          gcongr
          exact abs_add_three _ _ _
    have := hω.trans (key _ _ _ _)
    linarith
  calc P {ω | ε ≤ dist (glrStatistic r (fun p => (X p ω : ℝ)) n (m n) -
        scanStatistic (fun p => (X p ω : ℝ)) n (m n) (μ₀ + μ₀ ^ 2 / r)) 0}
      ≤ P (E (firstDomain n (m n)) ∪ E (secondDomain n (m n)) ∪ E (crossRect n (m n)) ∪
          E (upperTriangle n)) := measure_mono hsub
    _ ≤ P (E (firstDomain n (m n))) + P (E (secondDomain n (m n))) +
          P (E (crossRect n (m n))) + P (E (upperTriangle n)) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ.toReal / 4) + ENNReal.ofReal (δ.toReal / 4) +
          ENNReal.ofReal (δ.toReal / 4) + ENNReal.ofReal (δ.toReal / 4) := by
        subst hEdef
        gcongr
        · exact hprob _ (hpos _ hK1)
        · exact hprob _ (hpos _ hK2)
        · exact hprob _ (hpos _ hK3)
        · exact hprob _ (hpos _ hK4)
    _ = δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show δ.toReal / 4 + δ.toReal / 4 + δ.toReal / 4 + δ.toReal / 4 = δ.toReal by ring,
          ENNReal.ofReal_toReal hδt]

end WantedExt.Biology.HiCTADBoundaryScanWanted
