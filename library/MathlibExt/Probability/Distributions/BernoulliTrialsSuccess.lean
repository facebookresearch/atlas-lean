/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# At least one success among independent Bernoulli trials

Let `ξ₀, ξ₁, …` be independent Bernoulli trials, each a success (`true`) with probability `p`,
and let `K` be a random number of trials, independent of the whole sequence. A success occurs
among the first `K` trials with probability `1 - E[(1 - p)^K] = 1 - G_K(1 - p)`, where `G_K` is
the probability generating function of `K` (`MathlibExt.Probability.pgf`); for a fixed number `n`
of trials this is `1 - (1 - p)^n`. If `K` has finite mean `E[K]`, then `s^{E[K]} ≤ G_K(s)` for
`0 < s ≤ 1`, as `x ↦ s^x` is convex (Jensen's inequality), so for `p < 1` putting the mean number
of trials in place of `K` overestimates the probability: a success occurs among the first `K`
trials with probability at most `1 - (1 - p)^{E[K]}`. For `0 ≤ p < 1` and `x ≥ 0`, the function
`1 - (1 - p)^x` lies between `p x / (1 + p x)` and `p x / (1 - p)`.

## Main results

* `measureReal_forall_lt_eq_pow`: the first `k` trials all fail with probability `(1 - p)^k`.
* `measureReal_exists_lt_eq_one_sub_pow`: a success occurs among the first `n` trials with
  probability `1 - (1 - p)^n`.
* `measureReal_exists_lt_eq_one_sub_pgf`: a success occurs among the first `K` trials with
  probability `1 - G_K(1 - p)`.
* `rpow_integral_le_pgf`: `s^{E[K]} ≤ G_K(s)` for `0 < s ≤ 1`.
* `measureReal_exists_lt_le_one_sub_rpow`: a success occurs among the first `K` trials with
  probability at most `1 - (1 - p)^{E[K]}`.
* `div_one_add_le_one_sub_rpow`, `one_sub_rpow_le_mul_div`:
  `p x / (1 + p x) ≤ 1 - (1 - p)^x ≤ p x / (1 - p)` for `0 ≤ p < 1` and `x ≥ 0`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), Chapter XI (generating functions).
* A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
  evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
  Nat. Med. 22 (2016), 262–269, <https://doi.org/10.1038/nm.4040>, Online Methods, which puts
  an estimate of the number of cell divisions in place of the number of trials.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For every `k`, the set of sequences of booleans whose first `k` terms are `false` is
measurable. -/
private lemma measurableSet_forall_lt_eq_false (k : ℕ) :
    MeasurableSet {f : ℕ → Bool | ∀ i < k, f i = false} := by
  have : {f : ℕ → Bool | ∀ i < k, f i = false} =
      ⋂ i ∈ Finset.range k, (fun f : ℕ → Bool ↦ f i) ⁻¹' {false} := by
    ext f
    simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ ↦ measurable_pi_apply i (measurableSet_singleton _)

/-- For a probability measure `P` and a measurable `ξ : Ω → Bool` with `P(ξ = true) = p`,
`P(ξ = false) = 1 - p`. -/
private lemma measureReal_eq_false [IsProbabilityMeasure P] {ξ : Ω → Bool} (hξ : Measurable ξ)
    {p : ℝ} (hp : P.real {ω | ξ ω = true} = p) : P.real {ω | ξ ω = false} = 1 - p := by
  have h : {ω | ξ ω = false} = {ω | ξ ω = true}ᶜ := by
    ext ω
    simp
  have hm : MeasurableSet {ω | ξ ω = true} := hξ (measurableSet_singleton true)
  rw [h, measureReal_compl hm, probReal_univ, hp]

/-- **All of the first `k` trials fail.** Let `P` be a probability measure and let
`ξ₀, ξ₁, …` be independent measurable random variables with values in `Bool` (the trials), each
`true` (a success) with probability `p`. Then the first `k` trials all fail with probability
`(1 - p)^k`. -/
theorem measureReal_forall_lt_eq_pow [IsProbabilityMeasure P] {ξ : ℕ → Ω → Bool} {p : ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hp : ∀ i, P.real {ω | ξ i ω = true} = p) (k : ℕ) :
    P.real {ω | ∀ i < k, ξ i ω = false} = (1 - p) ^ k := by
  have hset : {ω | ∀ i < k, ξ i ω = false} = ⋂ i ∈ Finset.range k, ξ i ⁻¹' {false} := by
    ext ω
    simp
  have hmul := hind.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ ↦ {false}) fun _ _ ↦ measurableSet_singleton _
  rw [hset, measureReal_def, hmul, ENNReal.toReal_prod]
  have hi : ∀ i, (P (ξ i ⁻¹' {false})).toReal = 1 - p := fun i ↦
    measureReal_eq_false (hξ i) (hp i)
  simp [hi]

/-- **At least one success among `n` trials.** Let `P` be a probability measure and let
`ξ₀, ξ₁, …` be independent measurable random variables with values in `Bool` (the trials), each
`true` (a success) with probability `p`. Then a success occurs among the first `n` trials with
probability `1 - (1 - p)^n`. -/
theorem measureReal_exists_lt_eq_one_sub_pow [IsProbabilityMeasure P] {ξ : ℕ → Ω → Bool} {p : ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hp : ∀ i, P.real {ω | ξ i ω = true} = p) (n : ℕ) :
    P.real {ω | ∃ i < n, ξ i ω = true} = 1 - (1 - p) ^ n := by
  have hc : {ω | ∃ i < n, ξ i ω = true} = {ω | ∀ i < n, ξ i ω = false}ᶜ := by
    ext ω
    simp
  have hm : MeasurableSet {ω | ∀ i < n, ξ i ω = false} :=
    (measurableSet_forall_lt_eq_false n).preimage (measurable_pi_iff.2 hξ)
  rw [hc, measureReal_compl hm, probReal_univ,
    measureReal_forall_lt_eq_pow hξ hind hp n]

/-- **At least one success among a random number of trials.** Let `P` be a probability measure,
let `ξ₀, ξ₁, …` be independent measurable random variables with values in `Bool` (the trials),
each `true` (a success) with probability `p`, and let `K` be a measurable random variable with
values in `ℕ` (the number of trials), independent of the whole sequence `(ξ i)`. Then a success
occurs among the first `K` trials with probability `1 - G_K(1 - p)`, where
`G_K(s) = E[s^K]` is the probability generating function of `K` (`pgf`). -/
theorem measureReal_exists_lt_eq_one_sub_pgf [IsProbabilityMeasure P] {K : Ω → ℕ}
    {ξ : ℕ → Ω → Bool} {p : ℝ} (hK : Measurable K) (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (hp : ∀ i, P.real {ω | ξ i ω = true} = p)
    (hKξ : IndepFun K (fun ω i ↦ ξ i ω) P) :
    P.real {ω | ∃ i < K ω, ξ i ω = true} = 1 - pgf K P (1 - p) := by
  have hseq : Measurable fun ω i ↦ ξ i ω := measurable_pi_iff.2 hξ
  -- the event that the first `k` trials all fail
  set C : ℕ → Set Ω := fun k ↦ (fun ω i ↦ ξ i ω) ⁻¹' {f : ℕ → Bool | ∀ i < k, f i = false}
    with hC
  have hCm : ∀ k, MeasurableSet (C k) := fun k ↦
    (measurableSet_forall_lt_eq_false k).preimage hseq
  have hCreal : ∀ k, P.real (C k) = (1 - p) ^ k := fun k ↦
    measureReal_forall_lt_eq_pow hξ hind hp k
  have hA : {ω | ∀ i < K ω, ξ i ω = false} = ⋃ k, (K ⁻¹' {k} ∩ C k) := by
    ext ω
    simp [hC]
  have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ K ⁻¹' {k} ∩ C k) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun ω hj hk ↦ hjk ?_
    exact hj.1.symm.trans hk.1
  have hmeas : ∀ k, MeasurableSet (K ⁻¹' {k} ∩ C k) := fun k ↦
    (hK (measurableSet_singleton k)).inter (hCm k)
  have hterm : ∀ k, P (K ⁻¹' {k} ∩ C k) = P (K ⁻¹' {k}) * P (C k) := fun k ↦
    hKξ.measure_inter_preimage_eq_mul {k} _ (measurableSet_singleton k)
      (measurableSet_forall_lt_eq_false k)
  have hp01 : |1 - p| ≤ 1 := by
    have h0 : 0 ≤ p := hp 0 ▸ measureReal_nonneg
    have h1 : p ≤ 1 := hp 0 ▸ measureReal_le_one
    rw [abs_le]
    constructor <;> linarith
  have hreal : P.real {ω | ∀ i < K ω, ξ i ω = false} = pgf K P (1 - p) := by
    rw [pgf_eq_tsum K P hK hp01, hA, measureReal_def, measure_iUnion hdisj hmeas,
      ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P _]
    refine tsum_congr fun k ↦ ?_
    rw [hterm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hCreal, mul_comm]
    rfl
  have hc : {ω | ∃ i < K ω, ξ i ω = true} = {ω | ∀ i < K ω, ξ i ω = false}ᶜ := by
    ext ω
    simp
  have hAm : MeasurableSet {ω | ∀ i < K ω, ξ i ω = false} := by
    rw [hA]
    exact MeasurableSet.iUnion hmeas
  rw [hc, measureReal_compl hAm, probReal_univ, hreal]

/-- **Jensen's inequality for the probability generating function.** Let `μ` be a probability
measure and let `X` be a measurable random variable with values in `ℕ` and finite mean `E[X]`.
Then `s^{E[X]} ≤ G_X(s) = E[s^X]` for every `0 < s ≤ 1`, where `G_X` is the probability
generating function of `X` (`pgf`). -/
theorem rpow_integral_le_pgf {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ}
    (hX : Measurable X) (hint : Integrable (fun ω ↦ (X ω : ℝ)) μ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) : s ^ (∫ ω, (X ω : ℝ) ∂μ) ≤ pgf X μ s := by
  set m := ∫ ω, (X ω : ℝ) ∂μ with hm
  -- the tangent line `g` of `x ↦ s^x` at `m` lies below it
  set g : Ω → ℝ := fun ω ↦ s ^ m * (1 - m * log s) + s ^ m * log s * (X ω : ℝ) with hg
  have htan : ∀ ω, g ω ≤ s ^ X ω := fun ω ↦ by
    have h1 : s ^ X ω = s ^ m * exp (((X ω : ℝ) - m) * log s) := by
      rw [← rpow_natCast, rpow_def_of_pos hs0, rpow_def_of_pos hs0, ← exp_add]
      ring_nf
    have h2 : g ω = s ^ m * (1 + ((X ω : ℝ) - m) * log s) := by
      simp only [hg]
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (((X ω : ℝ) - m) * log s)])
      (rpow_nonneg hs0.le m)
  have hlin : Integrable g μ := (integrable_const _).add (hint.const_mul _)
  have hval : ∫ ω, g ω ∂μ = s ^ m := by
    rw [hg, integral_add (integrable_const _) (hint.const_mul _), integral_const,
      integral_const_mul, ← hm, probReal_univ, one_smul]
    ring
  calc s ^ m = ∫ ω, g ω ∂μ := hval.symm
    _ ≤ ∫ ω, s ^ X ω ∂μ := integral_mono hlin
        (integrable_pow_of_abs_le_one hX (by rw [abs_of_pos hs0]; exact hs1)) htan
    _ = pgf X μ s := rfl

/-- **The mean number of trials overestimates the chance of a success.** Let `P` be a
probability measure, let `ξ₀, ξ₁, …` be independent measurable random variables with values in
`Bool` (the trials), each `true` (a success) with probability `p < 1`, and let `K` be a
measurable random variable with values in `ℕ` (the number of trials) and finite mean `E[K]`,
independent of the whole sequence `(ξ i)`. Then a success occurs among the first `K` trials with
probability at most `1 - (1 - p)^{E[K]}`. -/
theorem measureReal_exists_lt_le_one_sub_rpow [IsProbabilityMeasure P] {K : Ω → ℕ}
    {ξ : ℕ → Ω → Bool} {p : ℝ} (hK : Measurable K) (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (hp : ∀ i, P.real {ω | ξ i ω = true} = p)
    (hKξ : IndepFun K (fun ω i ↦ ξ i ω) P) (hint : Integrable (fun ω ↦ (K ω : ℝ)) P)
    (hp1 : p < 1) :
    P.real {ω | ∃ i < K ω, ξ i ω = true} ≤ 1 - (1 - p) ^ (∫ ω, (K ω : ℝ) ∂P) := by
  have h0 : 0 ≤ p := hp 0 ▸ measureReal_nonneg
  rw [measureReal_exists_lt_eq_one_sub_pgf hK hξ hind hp hKξ]
  linarith [rpow_integral_le_pgf hK hint (s := 1 - p) (by linarith) (by linarith)]

/-- **Lower bound on `1 - (1 - p)^x`.** For `0 ≤ p ≤ 1` and `x ≥ 0`,
`p x / (1 + p x) ≤ 1 - (1 - p)^x`. -/
theorem div_one_add_le_one_sub_rpow {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    p * x / (1 + p * x) ≤ 1 - (1 - p) ^ x := by
  have hpx : 0 ≤ p * x := mul_nonneg hp0 hx
  have h1 : (1 - p) ^ x ≤ exp (-(p * x)) := by
    calc (1 - p) ^ x ≤ exp (-p) ^ x :=
          rpow_le_rpow (by linarith) (one_sub_le_exp_neg p) hx
      _ = exp (-(p * x)) := by rw [← exp_mul]; ring_nf
  have h2 : exp (-(p * x)) ≤ 1 / (1 + p * x) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp (p * x)])
  have h3 : p * x / (1 + p * x) = 1 - 1 / (1 + p * x) := by
    field_simp
    ring
  linarith

/-- **Upper bound on `1 - (1 - p)^x`.** For `p < 1` and `x ≥ 0`,
`1 - (1 - p)^x ≤ p x / (1 - p)`. -/
theorem one_sub_rpow_le_mul_div {p x : ℝ} (hp1 : p < 1) (hx : 0 ≤ x) :
    1 - (1 - p) ^ x ≤ p * x / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  have hlog : -(p / (1 - p)) ≤ log (1 - p) := by
    have := one_sub_inv_le_log_of_pos hq
    have h : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by
      field_simp
      ring
    linarith
  have h1 : 1 + x * log (1 - p) ≤ (1 - p) ^ x := by
    rw [rpow_def_of_pos hq]
    linarith [add_one_le_exp (log (1 - p) * x), mul_comm x (log (1 - p))]
  have h2 : -(x * (p / (1 - p))) ≤ x * log (1 - p) := by
    have := mul_le_mul_of_nonneg_left hlog hx
    linarith
  have h3 : p * x / (1 - p) = x * (p / (1 - p)) := by ring
  linarith

end MathlibExt.Probability
