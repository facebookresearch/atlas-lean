/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior

/-!
# No adaptive stratified sampling has regret below order $K^{1/3}/n^{4/3}$

The mean of an integrand over a domain divided into $K$ strata of weights $w_i$ is estimated by
stratified sampling: a policy chooses the stratum of each of $n$ samples, possibly at random and
depending on the earlier samples. With $T_i$ samples of a stratum whose samples have variance
$\sigma_i^2$, the variance of the stratified estimate for a fixed allocation is $\sum_i w_i^2
\sigma_i^2 / T_i$, and the best allocation for known variances gives $(\sum_i w_i \sigma_i)^2/n$
(neither is formalized). The regret of a policy is the mean of the first quantity minus the second.
In the worst case over strata with Bernoulli samples, every policy has regret at least
$k^{1/3}/(100\, n^{4/3})$ for $K = 2k$ strata of equal weights and $n \ge 64000\, k$.

## Main statements

* `exists_le_stratified_regret`: the lower bound.

## References

* A. Carpentier and R. Munos, *Finite Time Analysis of Stratified Sampling for Monte Carlo*,
  NIPS 2011 (not read; unverified).
* A. Carpentier and R. Munos, *Minimax Number of Strata for Online Stratified Sampling: The Case
  of Noisy Samples*, Theoretical Computer Science 558, 2014 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

/-! ### Histories of Bernoulli arms -/

section Bridge

variable {K : ℕ}

-- The natural reward `1` or `0` of a Boolean outcome.
private def rew (b : Bool) : ℕ := if b then 1 else 0

-- The history with real rewards of a history of Boolean outcomes.
private noncomputable def emb {t : ℕ} (h : Fin t → Fin K × Bool) : History K t :=
  fun i ↦ ((h i).1, (rew (h i).2 : ℝ))

-- Different histories of Boolean outcomes give different histories of real rewards.
private theorem emb_injective (t : ℕ) : Function.Injective (emb (K := K) (t := t)) := by
  intro g h hgh
  funext i
  have h1 := congrFun hgh i
  simp only [emb, Prod.mk.injEq] at h1
  refine Prod.ext h1.1 ?_
  have h2 := h1.2
  cases hg : (g i).2 <;> cases hh : (h i).2 <;> simp_all [rew]

-- Appending a round commutes with passing to real rewards.
private theorem emb_snoc {t : ℕ} (g : Fin t → Fin K × Bool) (x : Fin K × Bool) :
    emb (Fin.snoc g x : Fin (t + 1) → Fin K × Bool) = Fin.snoc (emb g) (x.1, (rew x.2 : ℝ)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [emb]
  | cast i => simp [emb]

-- The number of rounds of `h` with outcome `v`.
private def cnt {t : ℕ} (v : Fin K × Bool) (h : Fin t → Fin K × Bool) : ℕ :=
  #{i | h i = v}

-- Appending a round with outcome `x` adds one to the count of `x`.
private theorem cnt_snoc {t : ℕ} (v : Fin K × Bool) (g : Fin t → Fin K × Bool)
    (x : Fin K × Bool) :
    cnt v (Fin.snoc g x : Fin (t + 1) → Fin K × Bool) = cnt v g + if x = v then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

-- The pull count of an arm is the number of its successes plus the number of its failures.
private theorem pullCount_emb {t : ℕ} (i : Fin K) (h : Fin t → Fin K × Bool) :
    pullCount i (emb h) = cnt (i, true) h + cnt (i, false) h := by
  induction t with
  | zero => simp [pullCount, cnt]
  | succ t ih =>
    rw [← Fin.snoc_init_self h, emb_snoc, pullCount_snoc, ih, cnt_snoc, cnt_snoc]
    generalize h (Fin.last t) = x
    obtain ⟨a, b⟩ := x
    by_cases hai : a = i
    · subst hai
      cases b <;> simp <;> omega
    · simp [hai]

-- The probability factor `∏ θ_i^(successes of i) (1 - θ_i)^(failures of i)` of a history.
private noncomputable def lik {t : ℕ} (θ : Fin K → ℝ) (h : Fin t → Fin K × Bool) : ℝ :=
  ∏ i, θ i ^ cnt (i, true) h * (1 - θ i) ^ cnt (i, false) h

-- Appending a round multiplies the probability factor by that of its outcome.
private theorem lik_snoc {t : ℕ} (θ : Fin K → ℝ) (g : Fin t → Fin K × Bool) (a : Fin K)
    (b : Bool) :
    lik θ (Fin.snoc g (a, b) : Fin (t + 1) → Fin K × Bool) =
      lik θ g * (if b then θ a else 1 - θ a) := by
  simp only [lik, cnt_snoc, pow_add]
  have e : ∀ i, θ i ^ cnt (i, true) g * θ i ^ (if (a, b) = (i, true) then 1 else 0) *
      ((1 - θ i) ^ cnt (i, false) g * (1 - θ i) ^ (if (a, b) = (i, false) then 1 else 0)) =
      (θ i ^ cnt (i, true) g * (1 - θ i) ^ cnt (i, false) g) *
        (θ i ^ (if (a, b) = (i, true) then 1 else 0) *
          (1 - θ i) ^ (if (a, b) = (i, false) then 1 else 0)) := fun i ↦ by ring
  simp only [e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single a]
  · cases b <;> simp
  · intro i _ hia
    have h1 : (a, b) ≠ (i, true) := fun h ↦ hia (congrArg Prod.fst h).symm
    simp [h1]
  · simp

-- The probability of a Boolean outcome under a Bernoulli arm.
private theorem law_atom (θ : Fin K → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (a : Fin K) (b : Bool) :
    (bernoulliEnvironment θ).law a {(rew b : ℝ)} =
      ENNReal.ofReal (if b then θ a else 1 - θ a) := by
  rw [reward_atom, Bayesian.binomialKernel_apply_singleton _ _ (hθ a).1 (hθ a).2]
  cases b <;> simp [rew]

-- The probability of a history of Boolean outcomes is a policy factor, free of the parameters,
-- times the probability factor of its outcomes.
private theorem exists_atom_eq (π : Policy K) {t : ℕ} (h : Fin t → Fin K × Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : Fin K → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      (canonicalLaw (bernoulliEnvironment θ) π t).real {emb h} = C * lik θ h := by
  induction t with
  | zero =>
    refine ⟨1, zero_le_one, fun θ _ ↦ ?_⟩
    rw [measureReal_def, canonicalLaw_zero,
      Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
    simp [lik, cnt]
  | succ t ih =>
    obtain ⟨C, hC0, hC⟩ := ih (Fin.init h)
    rw [← Fin.snoc_init_self h]
    generalize Fin.init h = g at hC ⊢
    generalize h (Fin.last t) = x
    obtain ⟨a, b⟩ := x
    refine ⟨C * (π.kernel t (emb g) {a}).toReal, by positivity, fun θ hθ ↦ ?_⟩
    have hθ0 := (hθ a).1
    have hθ1 := (hθ a).2
    rw [emb_snoc, measureReal_def, history_atom_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← measureReal_def, hC θ hθ, law_atom θ hθ, ENNReal.toReal_ofReal (by split_ifs <;> linarith),
      lik_snoc]
    ring

-- The histories of Boolean outcomes carry the whole probability.
private theorem sum_atom (π : Policy K) (θ : Fin K → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (t : ℕ) :
    ∑ h : Fin t → Fin K × Bool, canonicalLaw (bernoulliEnvironment θ) π t {emb h} = 1 := by
  set ν := bernoulliEnvironment θ with hν
  induction t with
  | zero =>
    rw [Fintype.sum_unique, canonicalLaw_zero,
      Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
  | succ t ih =>
    have hlaw : ∀ a, ν.law a {(rew true : ℝ)} + ν.law a {(rew false : ℝ)} = 1 := by
      intro a
      rw [hν, law_atom θ hθ, law_atom θ hθ]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (hθ a).1 (sub_nonneg.2 (hθ a).2)]
      simp
    have hg : ∀ g : Fin t → Fin K × Bool, ∑ x : Fin K × Bool,
        canonicalLaw ν π t {emb g} * π.kernel t (emb g) {x.1} * ν.law x.1 {(rew x.2 : ℝ)} =
          canonicalLaw ν π t {emb g} := by
      intro g
      simp only [mul_assoc, ← Finset.mul_sum]
      conv_rhs => rw [← mul_one (canonicalLaw ν π t {emb g})]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← mul_add, hlaw, mul_one]
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← (Fin.snocEquiv fun _ ↦ Fin K × Bool).sum_comp]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [emb_snoc, history_atom_snoc, hg]
    exact ih

-- Integrals under the canonical law of Bernoulli arms are finite sums over the histories of
-- Boolean outcomes.
private theorem integral_eq_sum (π : Policy K) (θ : Fin K → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {t : ℕ} (f : History K t → ℝ) :
    ∫ y, f y ∂canonicalLaw (bernoulliEnvironment θ) π t =
      ∑ h : Fin t → Fin K × Bool,
        (canonicalLaw (bernoulliEnvironment θ) π t).real {emb h} * f (emb h) := by
  classical
  set μ := canonicalLaw (bernoulliEnvironment θ) π t with hμ
  set E : Finset (History K t) := Finset.univ.image emb with hE
  have hinj : ∀ g ∈ (Finset.univ : Finset (Fin t → Fin K × Bool)), ∀ h ∈ Finset.univ,
      emb g = emb h → g = h := fun g _ h _ hgh ↦ emb_injective t hgh
  have hE1 : μ E = 1 := by
    rw [← sum_measure_singleton, Finset.sum_image hinj]
    exact sum_atom π θ hθ t
  have hae : ∀ᵐ y ∂μ, y ∈ (E : Set (History K t)) := by
    rw [ae_iff]
    change μ (E : Set (History K t))ᶜ = 0
    rw [measure_compl E.measurableSet (measure_ne_top _ _), hE1, measure_univ, tsub_self]
  calc ∫ y, f y ∂μ = ∫ y in (E : Set (History K t)), f y ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hae]
    _ = _ := by
        rw [setIntegral_finset E (IntegrableOn.of_finite E.finite_toSet), Finset.sum_image hinj]
        simp only [smul_eq_mul]

end Bridge

/-! ### The strata -/

/-- **The means of a family of $2k$ Bernoulli strata.** For a natural number $k$, a real number $p$
and $\varepsilon \in \{0, 1\}^k$, the vector of length $2k$ whose first $k$ entries are $1/2$ and
whose entry $k + j$ is $p$ if $\varepsilon_j = 1$ and $0$ if $\varepsilon_j = 0$.

Source: introduced here. -/
noncomputable def stratumMeans (k : ℕ) (p : ℝ) (ε : Fin k → Bool) : Fin (k + k) → ℝ :=
  Fin.append (fun _ ↦ 1 / 2) (fun j ↦ if ε j then p else 0)

/-! ### One history -/

section OneHistory

-- The contribution of the stratum `k + j` with `T` samples, for `y = (k/n)^(1/3)`, the mean
-- `p = y²`, the variance `v = p (1 - p)` and `x = k/n = y³`: `x² (T - 1)/4`, plus
-- `v / max(T, 1) - x √v - x v` when the stratum has the mean `p`.
private noncomputable def term (y : ℝ) (e : Bool) (T : ℕ) : ℝ :=
  (y ^ 3) ^ 2 * ((T : ℝ) - 1) / 4 + (if e then y ^ 2 * (1 - y ^ 2) / max (T : ℝ) 1 else 0) -
    (if e then 1 else 0) * (y ^ 3 * √(y ^ 2 * (1 - y ^ 2)) + y ^ 3 * (y ^ 2 * (1 - y ^ 2)))

-- A stratum of mean `0` with more than `1/(2p)` samples contributes at least `y⁴/8 - x²/4`.
private theorem term_false_ge {y : ℝ} (hy0 : 0 < y) (T : ℕ) :
    y ^ 4 / 8 * (if (T : ℝ) ≤ 1 / (2 * y ^ 2) then 0 else 1) - (y ^ 3) ^ 2 / 4 ≤
      term y false T := by
  simp only [term, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero, add_zero]
  split_ifs with hT
  · have : (0 : ℝ) ≤ (y ^ 3) ^ 2 * T / 4 := by positivity
    nlinarith
  · push Not at hT
    have hy2 : 0 < y ^ 2 := by positivity
    rw [div_lt_iff₀ (by positivity)] at hT
    nlinarith [mul_lt_mul_of_pos_left hT (by positivity : (0 : ℝ) < y ^ 4)]

-- A stratum of mean `p` contributes at least `-x²/2 - x v`, and at least
-- `y⁴ (1 - 2y²) - x²/2 - x v` with at most `1/(2p)` samples.
private theorem term_true_ge {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 40) (T : ℕ) :
    y ^ 4 * (1 - 2 * y ^ 2) * (if (T : ℝ) ≤ 1 / (2 * y ^ 2) then 1 else 0) - (y ^ 3) ^ 2 / 2 -
      y ^ 3 * (y ^ 2 * (1 - y ^ 2)) ≤ term y true T := by
  simp only [term, ↓reduceIte, one_mul]
  set v := y ^ 2 * (1 - y ^ 2) with hv
  set s := √v with hs
  set x := y ^ 3 with hx
  have hy2 : y ^ 2 ≤ 1 / 1600 := by nlinarith
  have hv0 : 0 ≤ v := by rw [hv]; nlinarith
  have hss : s ^ 2 = v := Real.sq_sqrt hv0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsy : s ≤ y := by
    rw [hs, Real.sqrt_le_left hy0.le]
    nlinarith
  set M := max (T : ℝ) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMT : x ^ 2 * ((T : ℝ) - 1) / 4 ≥ x ^ 2 * M / 4 - x ^ 2 / 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp only [hM, h0, Nat.cast_zero, zero_le_one, max_eq_right]
      nlinarith
    · have : (1 : ℝ) ≤ T := by exact_mod_cast h0
      rw [hM, max_eq_left this]
      nlinarith
  -- the square `(s - x M / 2)² / M ≥ 0`
  have hsq : 0 ≤ x ^ 2 * M / 4 + v / M - x * s := by
    have e : x ^ 2 * M / 4 + v / M - x * s = (s - x * M / 2) ^ 2 / M := by
      rw [← hss]
      field_simp
      ring
    rw [e]
    positivity
  split_ifs with hT
  · -- few samples
    have hMt : M ≤ 1 / (2 * y ^ 2) := by
      rw [hM]
      refine max_le hT ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hvM : 2 * y ^ 2 * v ≤ v / M := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hMt (by positivity : (0 : ℝ) ≤ 2 * y ^ 2 * v)
      have e : 2 * y ^ 2 * v * (1 / (2 * y ^ 2)) = v := by field_simp
      linarith
    have hxs : x * s ≤ y ^ 4 := by
      have : x * s ≤ x * y := mul_le_mul_of_nonneg_left hsy (by positivity)
      have e : x * y = y ^ 4 := by rw [hx]; ring
      linarith
    have hT1 : x ^ 2 * ((T : ℝ) - 1) / 4 ≥ -(x ^ 2 / 4) := by
      have : (0 : ℝ) ≤ x ^ 2 * T / 4 := by positivity
      nlinarith
    have e2 : 2 * y ^ 2 * v = 2 * y ^ 4 * (1 - y ^ 2) := by rw [hv]; ring
    nlinarith
  · nlinarith

-- For one history with `T i` samples of the stratum `i`, `n` samples in all: the variance formula
-- minus the variance of the best allocation, both multiplied by `K²`, is at least the sum of the
-- contributions of the strata `k + j`.
private theorem sum_term_le {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1 / 40) (hy3 : y ^ 3 = k / n) (ε : Fin k → Bool) (T : Fin (k + k) → ℕ)
    (hT : ∑ i, T i = n) :
    ∑ j, term y (ε j) (T (Fin.natAdd k j)) ≤
      ∑ i, stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i) / max (T i : ℝ) 1 -
        (∑ i, √(stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i))) ^ 2 / n := by
  set v := y ^ 2 * (1 - y ^ 2) with hv
  set s := √v with hs
  set x := y ^ 3 with hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hv0 : 0 ≤ v := mul_nonneg (sq_nonneg y) (by linarith)
  have hss : s ^ 2 = v := Real.sq_sqrt hv0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- the two groups of strata
  set Tl : Fin k → ℝ := fun i ↦ (T (Fin.castAdd k i) : ℝ) with hTl
  set Th : Fin k → ℝ := fun j ↦ (T (Fin.natAdd k j) : ℝ) with hTh
  set N := ∑ j, Th j with hN
  set m : ℝ := ∑ j, if ε j then (1 : ℝ) else 0 with hm
  have hTn : ∑ i, Tl i + N = n := by
    have := congrArg (fun z : ℕ ↦ (z : ℝ)) hT
    simp only [Nat.cast_sum] at this
    rw [Fin.sum_univ_add] at this
    exact this
  have hTl0 : ∀ i, 0 ≤ Tl i := fun i ↦ Nat.cast_nonneg _
  have hTh0 : ∀ j, 0 ≤ Th j := fun j ↦ Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ hTh0 j
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  have hmk : m ≤ k := by
    calc m ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = k := by simp
  -- the values of the strata
  have hlo : ∀ i, stratumMeans k (y ^ 2) ε (Fin.castAdd k i) = 1 / 2 := fun i ↦ by
    simp [stratumMeans]
  have hhi : ∀ j, stratumMeans k (y ^ 2) ε (Fin.natAdd k j) = if ε j then y ^ 2 else 0 :=
    fun j ↦ by rw [stratumMeans, Fin.append_right]
  have hsum1 : ∑ i, stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i) /
      max (T i : ℝ) 1 = ∑ i, (1 / 4) / max (Tl i) 1 +
        ∑ j, (if ε j then v / max (Th j) 1 else 0) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlo]
      norm_num
      rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hhi]
      split_ifs
      · rfl
      · simp
  have hsum2 : ∑ i, √(stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i)) =
      k / 2 + m * s := by
    rw [Fin.sum_univ_add]
    congr 1
    · simp only [hlo]
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp only [hhi, hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [hs, hv]
  have hsum3 : ∑ j, term y (ε j) (T (Fin.natAdd k j)) =
      x ^ 2 * (N - k) / 4 + ∑ j, (if ε j then v / max (Th j) 1 else 0) - m * (x * s + x * v) := by
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div, hm, hN, hTh]
    simp
    rfl
  rw [hsum1, hsum2, hsum3]
  -- Cauchy–Schwarz on the first group
  set A := ∑ i, max (Tl i) 1 with hA
  have hA0 : 0 < A := by
    calc (0 : ℝ) < ∑ _i : Fin k, (1 : ℝ) := by simp; linarith
      _ ≤ A := Finset.sum_le_sum fun i _ ↦ le_max_right _ _
  have hAle : A ≤ n - N + k := by
    calc A ≤ ∑ i, (Tl i + 1) :=
          Finset.sum_le_sum fun i _ ↦ max_le (by linarith) (by linarith [hTl0 i])
      _ = n - N + k := by rw [Finset.sum_add_distrib]; simp; linarith
  have hcs : (k : ℝ) ^ 2 / A ≤ ∑ i, 1 / max (Tl i) 1 := by
    have := Finset.sq_sum_div_le_sum_sq_div (s := univ) (fun _ : Fin k ↦ (1 : ℝ))
      (g := fun i ↦ max (Tl i) 1) fun i _ ↦ by positivity
    simpa using this
  have hpos : 0 < n - N + k := by linarith [hTn, Finset.sum_nonneg fun i (_ : i ∈ univ) ↦ hTl0 i]
  have h1 : (k : ℝ) ^ 2 / (n - N + k) ≤ (k : ℝ) ^ 2 / A :=
    div_le_div_of_nonneg_left (by positivity) hA0 hAle
  have h2 : (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 * (N - k) / n ^ 2 ≤ (k : ℝ) ^ 2 / (n - N + k) := by
    rw [div_add_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hn0.le) (sq_nonneg (N - k))]
  have hfirst : ∑ i, (1 / 4 : ℝ) / max (Tl i) 1 = (1 / 4) * ∑ i, 1 / max (Tl i) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfirst]
  -- the rest
  have hxk : x = k / n := hy3
  have e1 : x ^ 2 * (N - k) / 4 = (k : ℝ) ^ 2 * (N - k) / n ^ 2 / 4 := by
    rw [hxk]
    ring
  have e2 : m * (x * s + x * v) = (k * m * s + k * m * v) / n := by
    rw [hxk]
    field_simp
  have e3 : (k / 2 + m * s) ^ 2 / n = ((k : ℝ) ^ 2 / 4 + k * m * s + m ^ 2 * v) / n := by
    rw [← hss]
    ring
  have hmv : m ^ 2 * v ≤ k * m * v := by
    have := mul_le_mul_of_nonneg_right hmk (mul_nonneg hm0 hv0)
    nlinarith
  have e4 : ((k : ℝ) ^ 2 / 4 + k * m * s + m ^ 2 * v) / n ≤
      (k : ℝ) ^ 2 / n / 4 + (k * m * s + k * m * v) / n := by
    have e : (k : ℝ) ^ 2 / n / 4 + (k * m * s + k * m * v) / n =
        ((k : ℝ) ^ 2 / 4 + k * m * s + k * m * v) / n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  rw [e1, e2, e3]
  linarith [hcs, h1, h2, e4]

end OneHistory

/-! ### Two values of the mean of one stratum -/

section Average

variable {H : Type*} [Fintype H]

-- Two laws `a` and `b` of the history, `b` giving at least half the probability of `a` to every
-- history with at most `1/(2p)` samples of the stratum: the mean contribution of the stratum
-- under `a` with mean `0`, plus that under `b` with mean `p`, is at least `y⁴/8 - 3x²/4 - x v`.
private theorem le_add_term {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 40) (T : H → ℕ) (a b : H → ℝ)
    (ha0 : ∀ h, 0 ≤ a h) (hb0 : ∀ h, 0 ≤ b h) (ha1 : ∑ h, a h = 1) (hb1 : ∑ h, b h = 1)
    (hab : ∀ h, (T h : ℝ) ≤ 1 / (2 * y ^ 2) → a h ≤ 2 * b h) :
    y ^ 4 / 8 - 3 * (y ^ 3) ^ 2 / 4 - y ^ 3 * (y ^ 2 * (1 - y ^ 2)) ≤
      ∑ h, a h * term y false (T h) + ∑ h, b h * term y true (T h) := by
  have hy2 : y ^ 2 ≤ 1 / 1600 := by nlinarith
  have hpt : ∀ h, a h * (y ^ 4 / 8 - (y ^ 3) ^ 2 / 4) -
      b h * ((y ^ 3) ^ 2 / 2 + y ^ 3 * (y ^ 2 * (1 - y ^ 2))) ≤
      a h * term y false (T h) + b h * term y true (T h) := by
    intro h
    have h0 := mul_le_mul_of_nonneg_left (term_false_ge hy0 (T h)) (ha0 h)
    have h1 := mul_le_mul_of_nonneg_left (term_true_ge hy0 hy1 (T h)) (hb0 h)
    have hy4 : 0 ≤ y ^ 4 := by positivity
    split_ifs at h0 h1 with hT
    · have hb := hab h hT
      have : a h * (y ^ 4 / 8) ≤ b h * (y ^ 4 * (1 - 2 * y ^ 2) * 1) := by
        have e : y ^ 4 / 8 ≤ y ^ 4 * (1 - 2 * y ^ 2) / 2 := by nlinarith
        calc a h * (y ^ 4 / 8) ≤ a h * (y ^ 4 * (1 - 2 * y ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left e (ha0 h)
          _ ≤ 2 * b h * (y ^ 4 * (1 - 2 * y ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right hb (by nlinarith)
          _ = b h * (y ^ 4 * (1 - 2 * y ^ 2) * 1) := by ring
      nlinarith
    · nlinarith
  calc y ^ 4 / 8 - 3 * (y ^ 3) ^ 2 / 4 - y ^ 3 * (y ^ 2 * (1 - y ^ 2)) =
        ∑ h, (a h * (y ^ 4 / 8 - (y ^ 3) ^ 2 / 4) -
          b h * ((y ^ 3) ^ 2 / 2 + y ^ 3 * (y ^ 2 * (1 - y ^ 2)))) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ha1, hb1]
        ring
    _ ≤ ∑ h, (a h * term y false (T h) + b h * term y true (T h)) :=
        Finset.sum_le_sum fun h _ ↦ hpt h
    _ = _ := Finset.sum_add_distrib

-- Averaging over `ε ∈ {0, 1}^k`: if flipping `ε j` from `0` to `1` keeps at least half the
-- probability of every history with at most `1/(2p)` samples of the stratum `k + j`, then for
-- some `ε` the sum over `j` of the mean contributions is at least `k (y⁴/8 - 3x²/4 - x v)/2`.
private theorem exists_le_sum_term {k : ℕ} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 40)
    (P : (Fin k → Bool) → H → ℝ) (hP0 : ∀ ε h, 0 ≤ P ε h) (hP1 : ∀ ε, ∑ h, P ε h = 1)
    (T : Fin k → H → ℕ)
    (hpair : ∀ ε j h, ε j = false → (T j h : ℝ) ≤ 1 / (2 * y ^ 2) →
      P ε h ≤ 2 * P (Function.update ε j true) h) :
    ∃ ε, k * ((y ^ 4 / 8 - 3 * (y ^ 3) ^ 2 / 4 - y ^ 3 * (y ^ 2 * (1 - y ^ 2))) / 2) ≤
      ∑ j, ∑ h, P ε h * term y (ε j) (T j h) := by
  classical
  set c := y ^ 4 / 8 - 3 * (y ^ 3) ^ 2 / 4 - y ^ 3 * (y ^ 2 * (1 - y ^ 2)) with hc
  -- one stratum
  have hj : ∀ j, (Fintype.card (Fin k → Bool) : ℝ) * (c / 2) ≤
      ∑ ε, ∑ h, P ε h * term y (ε j) (T j h) := by
    intro j
    set φ : (Fin k → Bool) → ℝ := fun ε ↦ ∑ h, P ε h * term y (ε j) (T j h) with hφ
    have hpair' : ∀ ε, ε j = false → c ≤ φ ε + φ (Function.update ε j true) := by
      intro ε hε
      have := le_add_term hy0 hy1 (T j) (P ε) (P (Function.update ε j true)) (hP0 ε)
        (hP0 _) (hP1 ε) (hP1 _) fun h hT ↦ hpair ε j h hε hT
      simp only [hφ, hε, Function.update_self]
      exact this
    set σ : (Fin k → Bool) → (Fin k → Bool) := fun ε ↦ Function.update ε j (!ε j) with hσ
    have hinv : Function.Involutive σ := by
      intro ε
      simp only [hσ, Function.update_self, Bool.not_not, Function.update_idem,
        Function.update_eq_self]
    have hsum : ∑ ε, φ (σ ε) = ∑ ε, φ ε := Equiv.sum_comp (hinv.toPerm σ) φ
    have hpt : ∀ ε, c ≤ φ ε + φ (σ ε) := by
      intro ε
      cases hε : ε j
      · have := hpair' ε hε
        simpa [hσ, hε] using this
      · have h1 : (σ ε) j = false := by simp [hσ, hε]
        have h2 : Function.update (σ ε) j true = ε := by
          simp only [hσ, hε, Bool.not_true, Function.update_idem]
          exact Function.update_eq_self_iff.2 hε.symm
        have := hpair' (σ ε) h1
        rw [h2] at this
        linarith
    have h2 : (Fintype.card (Fin k → Bool) : ℝ) * c ≤ 2 * ∑ ε, φ ε := by
      calc (Fintype.card (Fin k → Bool) : ℝ) * c = ∑ _ε : Fin k → Bool, c := by simp
        _ ≤ ∑ ε, (φ ε + φ (σ ε)) := Finset.sum_le_sum fun ε _ ↦ hpt ε
        _ = 2 * ∑ ε, φ ε := by rw [Finset.sum_add_distrib, hsum]; ring
    linarith
  have hall : ∑ _ε : Fin k → Bool, (k : ℝ) * (c / 2) ≤
      ∑ ε, ∑ j, ∑ h, P ε h * term y (ε j) (T j h) := by
    rw [Finset.sum_comm]
    calc ∑ _ε : Fin k → Bool, (k : ℝ) * (c / 2) =
          ∑ _j : Fin k, (Fintype.card (Fin k → Bool) : ℝ) * (c / 2) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hj j
  obtain ⟨ε, -, hε⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hall
  exact ⟨ε, hε⟩

-- The lower bound for laws of the history on a finite set, with the pull counts `T`.
private theorem exists_le_regret_finite {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1 / 40) (hy3 : y ^ 3 = k / n) (P : (Fin k → Bool) → H → ℝ)
    (hP0 : ∀ ε h, 0 ≤ P ε h) (hP1 : ∀ ε, ∑ h, P ε h = 1) (T : Fin (k + k) → H → ℕ)
    (hT : ∀ h, ∑ i, T i h = n)
    (hpair : ∀ ε j h, ε j = false → (T (Fin.natAdd k j) h : ℝ) ≤ 1 / (2 * y ^ 2) →
      P ε h ≤ 2 * P (Function.update ε j true) h) :
    ∃ ε : Fin k → Bool, 1 / 100 * y / n ≤
      ∑ h, P ε h * ∑ i, (1 / (k + k : ℝ)) ^ 2 *
          (stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i)) / max (T i h : ℝ) 1 -
        (∑ i, 1 / (k + k : ℝ) *
          √(stratumMeans k (y ^ 2) ε i * (1 - stratumMeans k (y ^ 2) ε i))) ^ 2 / n := by
  obtain ⟨ε, hε⟩ := exists_le_sum_term hy0 hy1 P hP0 hP1 (fun j h ↦ T (Fin.natAdd k j) h) hpair
  refine ⟨ε, ?_⟩
  set θ := stratumMeans k (y ^ 2) ε with hθ
  set K : ℝ := k + k with hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set B : H → ℝ := fun h ↦ ∑ i, θ i * (1 - θ i) / max (T i h : ℝ) 1 -
    (∑ i, √(θ i * (1 - θ i))) ^ 2 / n with hB
  have e1 : ∑ h, P ε h * ∑ i, (1 / K) ^ 2 * (θ i * (1 - θ i)) / max (T i h : ℝ) 1 =
      (1 / K) ^ 2 * ∑ h, P ε h * ∑ i, θ i * (1 - θ i) / max (T i h : ℝ) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have e2 : (∑ i, 1 / K * √(θ i * (1 - θ i))) ^ 2 / n =
      (1 / K) ^ 2 * ((∑ i, √(θ i * (1 - θ i))) ^ 2 / n) := by
    rw [← Finset.mul_sum]
    ring
  have e3 : ∑ h, P ε h * B h = ∑ h, P ε h * ∑ i, θ i * (1 - θ i) / max (T i h : ℝ) 1 -
      (∑ i, √(θ i * (1 - θ i))) ^ 2 / n := by
    simp only [hB, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
  have hBge : ∑ j, ∑ h, P ε h * term y (ε j) (T (Fin.natAdd k j) h) ≤ ∑ h, P ε h * B h := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_term_le hk hn hy0 hy1 hy3 ε (fun i ↦ T i h) (hT h))
      (hP0 ε h)
  rw [e1, e2]
  have hsplit : (1 / K) ^ 2 * ∑ h, P ε h * ∑ i, θ i * (1 - θ i) / max (T i h : ℝ) 1 -
      (1 / K) ^ 2 * ((∑ i, √(θ i * (1 - θ i))) ^ 2 / n) = (1 / K) ^ 2 * ∑ h, P ε h * B h := by
    rw [e3]
    ring
  rw [hsplit]
  -- the constants
  set c := y ^ 4 / 8 - 3 * (y ^ 3) ^ 2 / 4 - y ^ 3 * (y ^ 2 * (1 - y ^ 2)) with hc
  have hc25 : 2 * y ^ 4 / 25 ≤ c := by
    have hfac : 0 ≤ 9 / 200 - 3 * y ^ 2 / 4 - y * (1 - y ^ 2) := by nlinarith
    have e : c - 2 * y ^ 4 / 25 = y ^ 4 * (9 / 200 - 3 * y ^ 2 / 4 - y * (1 - y ^ 2)) := by
      rw [hc]
      ring
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ y ^ 4) hfac]
  have hyn : y / n = y ^ 4 / k := by
    have hk' : (0 : ℝ) < k := by linarith
    rw [show y ^ 4 = y * y ^ 3 by ring, hy3]
    field_simp
  have hK2 : (1 / K) ^ 2 * (k * (c / 2)) = c / (8 * k) := by
    rw [hK]
    have hk' : (0 : ℝ) < k := by linarith
    field_simp
    ring
  calc 1 / 100 * y / n = y ^ 4 / (100 * k) := by
        rw [mul_div_assoc, hyn]
        ring
    _ ≤ c / (8 * k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = (1 / K) ^ 2 * (k * (c / 2)) := hK2.symm
    _ ≤ (1 / K) ^ 2 * ∑ h, P ε h * B h :=
        mul_le_mul_of_nonneg_left (hε.trans hBge) (by positivity)

end Average

/-! ### The theorem -/

-- The means of the strata lie in `[0, 1]`.
private theorem stratumMeans_mem {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : Fin k → Bool)
    (i : Fin (k + k)) : 0 ≤ stratumMeans k p ε i ∧ stratumMeans k p ε i ≤ 1 := by
  induction i using Fin.addCases with
  | left i => rw [stratumMeans, Fin.append_left]; norm_num
  | right j =>
    rw [stratumMeans, Fin.append_right]
    split_ifs
    · exact ⟨hp0, hp1⟩
    · norm_num

-- Flipping `ε j` changes only the mean of the stratum `k + j`.
private theorem stratumMeans_update {k : ℕ} (p : ℝ) (ε : Fin k → Bool) (j : Fin k) (b : Bool)
    (i : Fin (k + k)) (hi : i ≠ Fin.natAdd k j) :
    stratumMeans k p (Function.update ε j b) i = stratumMeans k p ε i := by
  induction i using Fin.addCases with
  | left i => simp only [stratumMeans, Fin.append_left]
  | right j' =>
    have hj : j' ≠ j := fun h ↦ hi (by rw [h])
    simp only [stratumMeans, Fin.append_right, Function.update_of_ne hj]

/-- **For $K = 2k$ strata of equal weights and $n \ge 64000k$ samples, every adaptive stratified
sampling policy has regret at least $k^{1/3}/(100 n^{4/3})$ for some family of Bernoulli strata.**
The mean of an integrand is estimated by stratified sampling with $K = 2k$ strata of equal weights
$w_i = 1/K$, $k \ge 1$, and $n \ge 64000\, k$ samples. A policy chooses the stratum of each sample,
possibly at random and depending on the strata and values of the earlier samples, and $T_i$ is the
number of samples of the stratum $i$ after the $n$ samples. With $\sigma_i^2$ the variance of the
samples of the stratum $i$, the regret of the policy is $$\mathbb{E}\Big[\sum_i \frac{w_i^2
\sigma_i^2}{\max(T_i, 1)}\Big] - \frac{\Sigma_w^2}{n}, \qquad \Sigma_w = \sum_i w_i \sigma_i,$$ the
mean of the variance formula of the stratified estimate minus $\Sigma_w^2/n$, the value of this
formula for the allocation $T_i = n w_i \sigma_i / \Sigma_w$ made with known variances. Writing
$\max(T_i, 1)$ makes the regret smaller than with $T_i$: the variance formula is infinite when a
stratum with positive variance has no sample.

Let $p = (k/n)^{2/3}$. For $\varepsilon \in \{0, 1\}^k$, let the samples of the first $k$ strata
be Bernoulli with mean $1/2$ and those of the stratum $k + j$ Bernoulli with mean $p$ if
$\varepsilon_j = 1$ and constant $0$ if $\varepsilon_j = 0$. For every policy there is an
$\varepsilon$ for which the regret is at least $\frac{1}{100} \frac{k^{1/3}}{n^{4/3}}$.

So for a fixed even number of strata of equal weights no policy has a worst-case regret below order
$n^{-4/3}$. The bound is a worst-case statement: the family of strata depends on the policy, and it
says nothing about fixed strata with given variances. The regret is defined with the variance
formula at the numbers of samples $T_i$, which is not the mean squared error of the estimate when
the allocation is adaptive. The strata are numbered from $0$ in the formal statement, and the
constant is not optimized.

Source: a minimax lower bound of order $K^{1/3}/n^{4/3}$ on the regret of adaptive stratified
sampling, as defined there, is in A. Carpentier and R. Munos, *Minimax Number of Strata for Online
Stratified Sampling: The Case of Noisy Samples*, Theoretical Computer Science 558, 2014 (not read;
unverified); adaptive stratified sampling and its regret are studied in A. Carpentier and R. Munos,
*Finite Time Analysis of Stratified Sampling for Monte Carlo*, NIPS 2011 (not read; unverified).
Derived here: the bound in this form, for Bernoulli strata, with the constant $1/100$ for $n \ge
64000\, k$, with its proof. -/
theorem exists_le_stratified_regret {k n : ℕ} (hk : 1 ≤ k) (hn : 64000 * k ≤ n)
    (π : Policy (k + k)) :
    ∃ ε : Fin k → Bool,
      let θ := stratumMeans k (((k : ℝ) / n) ^ ((2 : ℝ) / 3)) ε
      1 / 100 * (k : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) ≤
        ∫ h, ∑ i, (1 / (k + k : ℝ)) ^ 2 * (θ i * (1 - θ i)) / max (pullCount i h : ℝ) 1
            ∂canonicalLaw (bernoulliEnvironment θ) π n -
          (∑ i, 1 / (k + k : ℝ) * √(θ i * (1 - θ i))) ^ 2 / n := by
  classical
  have hnpos : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := (k : ℝ) / n with hx
  have hx0 : 0 < x := div_pos hk0 hn0
  set y : ℝ := x ^ ((1 : ℝ) / 3) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy3 : y ^ 3 = k / n := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
    exact hx
  have hy2 : x ^ ((2 : ℝ) / 3) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy1 : y ≤ 1 / 40 := by
    have hx1 : y ^ 3 ≤ (1 / 40) ^ 3 := by
      rw [hy3, div_le_iff₀ hn0]
      have : (64000 * k : ℝ) ≤ n := by exact_mod_cast hn
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) hx1
  have hp0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hp1 : y ^ 2 ≤ 1 := by nlinarith
  -- the bound as `y / n`
  have hrate : 1 / 100 * (k : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((4 : ℝ) / 3) = 1 / 100 * y / n := by
    rw [hy, hx, Real.div_rpow hk0.le hn0.le, show (4 : ℝ) / 3 = 1 / 3 + 1 by norm_num,
      Real.rpow_add hn0, Real.rpow_one]
    field_simp
  simp only [hy2, hrate]
  -- the finite model
  set θ : (Fin k → Bool) → Fin (k + k) → ℝ := fun ε ↦ stratumMeans k (y ^ 2) ε with hθ
  have hθm : ∀ ε i, 0 ≤ θ ε i ∧ θ ε i ≤ 1 := fun ε i ↦ stratumMeans_mem hp0 hp1 ε i
  choose C hC0 hC using fun h : Fin n → Fin (k + k) × Bool ↦ exists_atom_eq π h
  set P : (Fin k → Bool) → (Fin n → Fin (k + k) × Bool) → ℝ := fun ε h ↦
    (canonicalLaw (bernoulliEnvironment (θ ε)) π n).real {emb h} with hP
  have hP0 : ∀ ε h, 0 ≤ P ε h := fun ε h ↦ measureReal_nonneg
  have hP1 : ∀ ε, ∑ h, P ε h = 1 := by
    intro ε
    simp only [hP, measureReal_def]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, sum_atom π (θ ε) (hθm ε),
      ENNReal.toReal_one]
  set T : Fin (k + k) → (Fin n → Fin (k + k) × Bool) → ℕ := fun i h ↦ pullCount i (emb h)
    with hT
  have hTsum : ∀ h, ∑ i, T i h = n := fun h ↦ sum_pullCount (emb h)
  have hpair : ∀ ε j h, ε j = false → (T (Fin.natAdd k j) h : ℝ) ≤ 1 / (2 * y ^ 2) →
      P ε h ≤ 2 * P (Function.update ε j true) h := by
    intro ε j h hεj hTj
    set a := Fin.natAdd k j with ha
    set ε' := Function.update ε j true with hε'
    have hPe : P ε h = C h * lik (θ ε) h := hC h (θ ε) (hθm ε)
    have hPe' : P ε' h = C h * lik (θ ε') h := hC h (θ ε') (hθm ε')
    -- the factor of the stratum `a` and the others
    set R := ∏ i ∈ univ.erase a, θ ε i ^ cnt (i, true) h * (1 - θ ε i) ^ cnt (i, false) h
      with hR
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (hθm ε i).1 _) (pow_nonneg (sub_nonneg.2 (hθm ε i).2) _)
    have hlik : lik (θ ε) h = θ ε a ^ cnt (a, true) h * (1 - θ ε a) ^ cnt (a, false) h * R :=
      (Finset.mul_prod_erase univ _ (mem_univ a)).symm
    have hlik' : lik (θ ε') h = θ ε' a ^ cnt (a, true) h * (1 - θ ε' a) ^ cnt (a, false) h * R := by
      rw [lik, ← Finset.mul_prod_erase univ _ (mem_univ a)]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hθ]
      simp only
      rw [stratumMeans_update _ ε j true i (Finset.ne_of_mem_erase hi)]
    have hθa : θ ε a = 0 := by
      simp only [hθ, ha, stratumMeans, Fin.append_right, hεj, Bool.false_eq_true, ↓reduceIte]
    have hθa' : θ ε' a = y ^ 2 := by
      simp only [hθ, ha, hε', stratumMeans, Fin.append_right, Function.update_self, ↓reduceIte]
    have hP'0 : 0 ≤ P ε' h := hP0 ε' h
    rcases Nat.eq_zero_or_pos (cnt (a, true) h) with hs | hs
    · -- no success in the stratum
      have hf : (cnt (a, false) h : ℝ) ≤ 1 / (2 * y ^ 2) := by
        have : T a h = cnt (a, true) h + cnt (a, false) h := pullCount_emb a h
        rw [this, hs, zero_add] at hTj
        exact hTj
      have hbern : 1 / 2 ≤ (1 - y ^ 2) ^ cnt (a, false) h := by
        have hb := one_add_mul_le_pow (a := -y ^ 2) (by nlinarith) (cnt (a, false) h)
        have hyp : 0 < y ^ 2 := by positivity
        have : (cnt (a, false) h : ℝ) * y ^ 2 ≤ 1 / 2 := by
          rw [le_div_iff₀ (by positivity)] at hf
          linarith
        rw [← sub_eq_add_neg] at hb
        linarith
      rw [hPe, hPe', hlik, hlik', hθa, hθa', hs]
      simp only [pow_zero, sub_zero, one_pow, one_mul]
      have hC0' := hC0 h
      nlinarith [mul_nonneg hC0' hR0]
    · -- a success in the stratum: probability `0` with mean `0`
      rw [hPe, hlik, hθa, zero_pow hs.ne']
      simp only [zero_mul, mul_zero]
      linarith
  obtain ⟨ε, hε⟩ := exists_le_regret_finite hk hnpos hy0 hy1 hy3 P hP0 hP1 T hTsum hpair
  refine ⟨ε, ?_⟩
  rw [integral_eq_sum π (θ ε) (hθm ε)]
  exact hε

end Cslib.MachineLearning.Bandit
