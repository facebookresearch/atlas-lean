/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
public import CSLibExt.MachineLearning.UCB.RegretBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# UCB on random arms drawn from a reservoir

A bandit has infinitely many arms: the mean of each new arm is drawn from an unknown law `ρ` on `[0,
1]`, the reservoir. Let `μ*` be a reference mean and `Δ = μ* - θ` the gap of an arm of mean `θ`.
Assume `β > 1`, `a > 0` and `a ε^β ≤ ρ{θ : μ* - θ ≤ ε} ≤ b ε^β` for every `ε ∈ (0, 1]`. For a
horizon `n ≥ 2`, a strategy that knows `n` and `β` draws the means of `K = ⌈n^{β/(1+β)}⌉` Bernoulli
arms independently from `ρ` and runs UCB with `δ = 1/n²` on them. Its expected regret is at most of
order `n^{β/(1+β)} log n`. No lower bound is proved here.

Proof ideas. For fixed means in `[0, μ*]`, the arms whose gap is at most twice the smallest drawn
gap cost together at most `2 n` times the smallest gap. Every other arm of gap `Δ` has expected pull
count `O(log n / Δ²)` under UCB and contributes `O(log n) min(1/Δ, n)` to the expected regret. The
smallest gap among `K` arms has mean at most of order `K^{-1/β}`, and `min(1/Δ, n)` has mean at most
`1 + b/(β - 1)`, by the layer cake formula; this is where `β > 1` is used. The regret is integrable
in the means because the canonical law of Bernoulli arms charges finitely many histories, with
probabilities that are polynomials in the means.

## Statement

* `randomArms_ucb_regret_le`: the bound on the expected regret, with explicit constants.

## References

* Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for Infinitely Many-Armed Bandits*, NIPS 2008,
  Theorem 2, PDF p. 6 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Cslib.MachineLearning.Bandit

open Cslib.MachineLearning.UCB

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

/-! ### One draw of the means -/

section Draw

variable {K : ℕ}

-- Sub-Gaussian parameters can be increased.
private theorem hasSubgaussianMGF_mono {X : ℝ → ℝ} {c c' : ℝ≥0} {μ : Measure ℝ}
    (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ where
  integrable_exp_mul t := h.integrable_exp_mul t
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.2 (by
    have : (c : ℝ) ≤ c' := hc
    have := sq_nonneg t
    nlinarith))

-- The rewards of a Bernoulli arm are `1`-sub-Gaussian around its mean.
private theorem hasSubgaussianMGF_bernoulli (p : Fin K → unitInterval) (i : Fin K) :
    HasSubgaussianMGF (fun r ↦ r - (bernoulliEnvironment (fun j ↦ (p j : ℝ))).mean i) 1
      ((bernoulliEnvironment (fun j ↦ (p j : ℝ))).law i) := by
  have hae : ∀ᵐ r ∂(bernoulliEnvironment (fun j ↦ (p j : ℝ))).law i, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [bernoulliEnvironment_law_eq_map_binomial,
      ae_map_iff (measurable_of_countable _).aemeasurable
        (p := fun r : ℝ ↦ r ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    filter_upwards [ae_le_of_hasLaw_binomial (n := 1) (p := p i) HasLaw.id] with b hb
    exact ⟨Nat.cast_nonneg b, by exact_mod_cast hb⟩
  have h := hasSubgaussianMGF_of_mem_Icc (X := fun r : ℝ ↦ r) aemeasurable_id hae
  refine hasSubgaussianMGF_mono h ?_
  rw [show ‖(1 : ℝ) - 0‖₊ = 1 by simp, ← NNReal.coe_le_coe]
  norm_num

-- For means in `[0, μs]` with `μs ≤ 1`, the expected regret of UCB with `δ = 1/n²` is at most
-- `2 n Δ_min + ∑_k (3 Δ_k + 64 log n min(1/Δ_k, n))`, with `Δ_k = μs - θ_k` and
-- `Δ_min = μs - max_k θ_k`.
private theorem regret_le_of_means [NeZero K] {μs : ℝ} {n : ℕ} (hn : 2 ≤ n) (θ : Fin K → ℝ)
    (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ μs) (hμs : μs ≤ 1) :
    ∫ h, ∑ t, (μs - θ (h t).1) ∂canonicalLaw (bernoulliEnvironment θ) (ucb (1 / (n : ℝ) ^ 2)) n ≤
      2 * n * (μs - univ.sup' univ_nonempty θ) +
        ∑ k, (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ n) := by
  set p : Fin K → unitInterval := fun k ↦ ⟨θ k, (hθ k).1, (hθ k).2.trans hμs⟩ with hp
  have hθp : θ = fun j ↦ (p j : ℝ) := rfl
  set ν := bernoulliEnvironment (fun j ↦ (p j : ℝ)) with hν
  set P := canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n with hP
  have hmean : ∀ k, ν.mean k = θ k := fun k ↦ bernoulliEnvironment_mean p k
  have hmax : ν.maxMean = univ.sup' univ_nonempty θ := by
    simp only [StochasticBandit.maxMean, hmean]
  set m := univ.sup' univ_nonempty θ with hm
  have hmk : ∀ k, θ k ≤ m := fun k ↦ le_sup' θ (mem_univ k)
  have hmμ : m ≤ μs := sup'_le _ _ fun k _ ↦ (hθ k).2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hL2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- The regret as a sum over the arms.
  have hint : ∀ k, Integrable (fun h : History K n ↦ (pullCount k h : ℝ)) P :=
    fun k ↦ integrable_pullCount P k
  have hsplit : ∫ h, ∑ t, (μs - θ (h t).1) ∂P =
      ∑ k, (∫ h, (pullCount k h : ℝ) ∂P) * (μs - θ k) := by
    simp_rw [sum_comp_fst_eq_sum_pullCount_mul (fun k ↦ μs - θ k)]
    rw [integral_finsetSum _ fun k _ ↦ (hint k).mul_const _]
    exact sum_congr rfl fun k _ ↦ integral_mul_const _ _
  have hsumN : ∑ k, ∫ h, (pullCount k h : ℝ) ∂P = n := by
    rw [← integral_finsetSum _ fun k _ ↦ hint k]
    have : ∀ h : History K n, ∑ k, (pullCount k h : ℝ) = n := fun h ↦ by
      exact_mod_cast sum_pullCount h
    simp only [this, integral_const, probReal_univ, one_smul]
  have hN0 : ∀ k, 0 ≤ ∫ h, (pullCount k h : ℝ) ∂P := fun k ↦
    integral_nonneg fun h ↦ Nat.cast_nonneg _
  have hNn : ∀ k, ∫ h, (pullCount k h : ℝ) ∂P ≤ n := fun k ↦ by
    calc ∫ h, (pullCount k h : ℝ) ∂P ≤ ∫ _h, (n : ℝ) ∂P :=
          integral_mono (hint k) (integrable_const _) fun h ↦ by exact_mod_cast pullCount_le k h
      _ = n := by simp
  -- The bound for one arm.
  have hk : ∀ k, (∫ h, (pullCount k h : ℝ) ∂P) * (μs - θ k) ≤
      2 * (μs - m) * ∫ h, (pullCount k h : ℝ) ∂P +
        (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ n) := by
    intro k
    set N := ∫ h, (pullCount k h : ℝ) ∂P
    set Δ := μs - θ k with hΔ
    have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (hθ k).2
    have hmin0 : 0 ≤ min Δ⁻¹ (n : ℝ) := le_min (inv_nonneg.2 hΔ0) (by positivity)
    have hLn : 0 ≤ 64 * Real.log n * min Δ⁻¹ (n : ℝ) := by
      have : 0 ≤ Real.log n := by linarith
      positivity
    by_cases hc : Δ ≤ 2 * (μs - m)
    · have := mul_le_mul_of_nonneg_left hc (hN0 k)
      nlinarith
    · push Not at hc
      have hgap : 0 < ν.maxMean - ν.mean k := by rw [hmax, hmean]; linarith
      have hucb := integral_pullCount_ucb_le (ν := ν) (hasSubgaussianMGF_bernoulli p) hgap n
      rw [hmax, hmean] at hucb
      have hΔpos : 0 < Δ := by linarith
      have hg2 : Δ ^ 2 / 4 ≤ (m - θ k) ^ 2 := by nlinarith
      have hNle : N ≤ 64 * Real.log n / Δ ^ 2 + 3 := by
        refine hucb.trans ?_
        have hgpos : 0 < (m - θ k) ^ 2 := by nlinarith
        have : 16 * Real.log n / (m - θ k) ^ 2 ≤ 16 * Real.log n / (Δ ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hg2
        have e : 16 * Real.log n / (Δ ^ 2 / 4) = 64 * Real.log n / Δ ^ 2 := by
          field_simp; ring
        linarith
      have hrest : 0 ≤ 2 * (μs - m) * N := mul_nonneg (by linarith) (hN0 k)
      rcases le_or_gt Δ⁻¹ (n : ℝ) with hinv | hinv
      · rw [min_eq_left hinv]
        have : N * Δ ≤ (64 * Real.log n / Δ ^ 2 + 3) * Δ := mul_le_mul_of_nonneg_right hNle hΔ0
        have e : (64 * Real.log n / Δ ^ 2 + 3) * Δ = 3 * Δ + 64 * Real.log n * Δ⁻¹ := by
          field_simp; ring
        linarith
      · rw [min_eq_right hinv.le]
        have h1 : N * Δ ≤ n * Δ := mul_le_mul_of_nonneg_right (hNn k) hΔ0
        have h2 : (n : ℝ) * Δ < 1 := by
          have := mul_lt_mul_of_pos_right hinv hΔpos
          rwa [inv_mul_cancel₀ hΔpos.ne'] at this
        have h3 : (1 : ℝ) ≤ 64 * Real.log n * n := by nlinarith
        linarith
  rw [hsplit]
  calc ∑ k, (∫ h, (pullCount k h : ℝ) ∂P) * (μs - θ k)
      ≤ ∑ k, (2 * (μs - m) * ∫ h, (pullCount k h : ℝ) ∂P +
          (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ n)) := sum_le_sum fun k _ ↦ hk k
    _ = 2 * n * (μs - m) + ∑ k, (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ n) := by
        rw [sum_add_distrib, ← mul_sum, hsumN]; ring

end Draw

/-! ### The reservoir -/

section Reservoir

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {μs : ℝ}

-- The probability that the gap is at least `t` decreases in `t`.
private theorem antitone_meas (f : ℝ → ℝ) : Antitone fun t ↦ ρ.real {θ | t ≤ f θ} :=
  fun _ _ hst ↦ measureReal_mono (fun _ hθ ↦ le_trans hst hθ) (measure_ne_top _ _)

-- `E[min(1/Δ, n)] ≤ 1 + b/(β - 1)` for the gap `Δ = μs - θ` of a draw from the reservoir.
private theorem integral_min_inv_le {β b : ℝ} (hθ : ∀ᵐ θ ∂ρ, θ ≤ μs) (hβ : 1 < β) (hb : 0 ≤ b)
    (hup : ∀ ε, 0 < ε → ε ≤ 1 → ρ.real {θ | μs - θ ≤ ε} ≤ b * ε ^ β) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ, min (μs - θ)⁻¹ (n : ℝ) ∂ρ ≤ 1 + b / (β - 1) := by
  set f : ℝ → ℝ := fun θ ↦ min (μs - θ)⁻¹ (n : ℝ) with hf
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfm : Measurable f := ((measurable_const.sub measurable_id).inv).min measurable_const
  have hnn : 0 ≤ᵐ[ρ] f := hθ.mono fun θ h ↦
    le_min (inv_nonneg.2 (sub_nonneg.2 h)) (Nat.cast_nonneg n)
  have hbdd : f ≤ᵐ[ρ] fun _ ↦ (n : ℝ) := ae_of_all _ fun θ ↦ min_le_right _ _
  have hint : Integrable f ρ := (integrable_const (n : ℝ)).mono' hfm.aestronglyMeasurable
    ((hnn.and hbdd).mono fun θ h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
  set g : ℝ → ℝ := fun t ↦ ρ.real {θ | t ≤ f θ} with hg
  have hanti : Antitone g := antitone_meas f
  have hlayer : ∫ θ, f θ ∂ρ = ∫ t in (0 : ℝ)..n, g t := by
    rw [MeasureTheory.Integrable.integral_eq_integral_Ioc_meas_le hint hnn hbdd,
      intervalIntegral.integral_of_le (by linarith)]
  have hβ0 : -β ≠ -1 := by intro h; linarith
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ b * t ^ (-β)) MeasureTheory.volume 1 n :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [Set.uIcc_of_le hnR]; intro h; linarith [h.1]))).const_mul b
  have h1 : ∫ t in (0 : ℝ)..1, g t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (hanti.intervalIntegrable)
      intervalIntegrable_const fun t _ ↦ measureReal_le_one
  have h2 : ∫ t in (1 : ℝ)..n, g t ≤ ∫ t in (1 : ℝ)..n, b * t ^ (-β) :=
    intervalIntegral.integral_mono_on hnR hanti.intervalIntegrable hrpow fun t ht ↦ by
      have ht0 : 0 < t := by linarith [ht.1]
      have hsub : {θ | t ≤ f θ} ⊆ {θ | μs - θ ≤ t⁻¹} := fun θ hθ' ↦ by
        have h3 : t ≤ (μs - θ)⁻¹ := le_trans hθ' (min_le_left _ _)
        have h4 : 0 < (μs - θ)⁻¹ := lt_of_lt_of_le ht0 h3
        have h5 : 0 < μs - θ := inv_pos.1 h4
        change μs - θ ≤ t⁻¹
        rw [le_inv_comm₀ h5 ht0]
        exact h3
      calc g t ≤ ρ.real {θ | μs - θ ≤ t⁻¹} := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ b * t⁻¹ ^ β := hup _ (inv_pos.2 ht0) (inv_le_one_of_one_le₀ ht.1)
        _ = b * t ^ (-β) := by rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  have h3 : ∫ t in (1 : ℝ)..n, b * t ^ (-β) ≤ b / (β - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hβ0, by
      rw [Set.uIcc_of_le hnR]; intro h; linarith [h.1]⟩)]
    have hn0 : 0 ≤ (n : ℝ) ^ (-β + 1) := Real.rpow_nonneg (by linarith) _
    rw [Real.one_rpow]
    have hb1 : β - 1 ≠ 0 := by linarith
    have hb2 : -β + 1 ≠ 0 := by intro h; linarith
    have e : b * (((n : ℝ) ^ (-β + 1) - 1) / (-β + 1)) =
        b / (β - 1) - b * (n : ℝ) ^ (-β + 1) / (β - 1) := by
      rw [show -β + 1 = -(β - 1) by ring, div_neg]
      field_simp
      ring
    rw [e]
    have : 0 ≤ b * (n : ℝ) ^ (-β + 1) / (β - 1) := div_nonneg (mul_nonneg hb hn0) (by linarith)
    linarith
  rw [hlayer, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    hanti.intervalIntegrable hanti.intervalIntegrable]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  linarith

-- The function `t ↦ 1` on `(0, s]` and `t ↦ exp(-t/s)` beyond, and its integral `s (1 + e^{-1})`.
private theorem integral_cut_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ if t ≤ s then (1 : ℝ) else Real.exp (-(1 / s) * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (if t ≤ s then (1 : ℝ) else Real.exp (-(1 / s) * t)) =
        (1 + Real.exp (-1)) * s := by
  set h : ℝ → ℝ := fun t ↦ if t ≤ s then (1 : ℝ) else Real.exp (-(1 / s) * t) with hh
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s := (Set.Ioc_union_Ioi_eq_Ioi hs.le).symm
  have h1 : IntegrableOn h (Set.Ioc 0 s) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioc
    simp [hh, ht.2]
  have h2 : IntegrableOn h (Set.Ioi s) := by
    refine (exp_neg_integrableOn_Ioi s (one_div_pos.2 hs)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    simp [hh, not_le.2 (Set.mem_Ioi.1 ht)]
  have hint : IntegrableOn h (Set.Ioi 0) := by rw [hU]; exact h1.union h2
  refine ⟨hint, ?_⟩
  rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have e1 : ∫ t in Set.Ioc 0 s, h t = s := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ)) (fun t ht ↦ by
      simp [hh, ht.2])]
    simp [hs.le]
  have e2 : ∫ t in Set.Ioi s, h t = s * Real.exp (-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ Real.exp (-(1 / s) * t))
      (fun t ht ↦ by simp [hh, not_le.2 (Set.mem_Ioi.1 ht)]),
      integral_exp_mul_Ioi (by simpa using hs) s]
    have : -(1 / s) * s = -1 := by field_simp
    rw [this]
    field_simp
  rw [e1, e2]
  ring

-- `E[Δ_min] ≤ (1 + 1/e) s` with `s = (aK)^{-1/β}`, for the smallest gap `μs - max_k θ_k` of `K`
-- independent draws.
private theorem integral_minGap_le {K : ℕ} [NeZero K] {a β : ℝ} (hρ : ρ (Set.Icc 0 1)ᶜ = 0)
    (hμs : μs ≤ 1) (hθ : ∀ᵐ θ ∂ρ, θ ≤ μs) (hβ : 1 < β) (ha : 0 < a)
    (hlow : ∀ ε, 0 < ε → ε ≤ 1 → a * ε ^ β ≤ ρ.real {θ | μs - θ ≤ ε}) :
    Integrable (fun θ : Fin K → ℝ ↦ μs - univ.sup' univ_nonempty θ) (Measure.pi fun _ ↦ ρ) ∧
      ∫ θ, (μs - univ.sup' univ_nonempty θ) ∂Measure.pi (fun _ : Fin K ↦ ρ) ≤
        (1 + Real.exp (-1)) * (a * K) ^ (-(1 / β)) := by
  set P := Measure.pi fun _ : Fin K ↦ ρ with hP
  have h01 : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hρ
  have hcoord : ∀ᵐ θ ∂P, ∀ k, 0 ≤ θ k ∧ θ k ≤ μs := by
    rw [ae_all_iff]
    intro k
    have hx : ∀ᵐ x ∂ρ, 0 ≤ x ∧ x ≤ μs := (h01.and hθ).mono fun x hx ↦ ⟨hx.1.1, hx.2⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin K ↦ ρ) (i := k)).eventually hx
  set D : (Fin K → ℝ) → ℝ := fun θ ↦ μs - univ.sup' univ_nonempty θ with hD
  have hDm : Measurable D := by
    have : (fun θ : Fin K → ℝ ↦ univ.sup' univ_nonempty θ) =
        univ.sup' univ_nonempty (fun k (θ : Fin K → ℝ) ↦ θ k) := by
      funext θ; rw [Finset.sup'_apply]
    simp only [hD, this]
    exact measurable_const.sub (Finset.measurable_sup' _ fun k _ ↦ measurable_pi_apply k)
  have hD01 : ∀ᵐ θ ∂P, 0 ≤ D θ ∧ D θ ≤ 1 := hcoord.mono fun θ hθ' ↦ by
    have k0 : Fin K := 0
    constructor
    · exact sub_nonneg.2 (sup'_le _ _ fun k _ ↦ (hθ' k).2)
    · have := le_sup' θ (mem_univ k0)
      simp only [hD]; linarith [(hθ' k0).1]
  have hint : Integrable D P := (integrable_const (1 : ℝ)).mono' hDm.aestronglyMeasurable
    (hD01.mono fun θ h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
  refine ⟨hint, ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have haK : 0 < a * K := mul_pos ha hKpos
  set s := (a * K) ^ (-(1 / β)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos haK _
  have hsβ : s ^ (-β) = a * K := by
    rw [hs, ← Real.rpow_mul haK.le]
    have : -(1 / β) * -β = 1 := by field_simp
    rw [this, Real.rpow_one]
  -- The probability that `t < Δ_min`.
  set g : ℝ → ℝ := fun t ↦ P.real {θ | t < D θ} with hg
  have hgK : ∀ t, g t = (ρ.real {x | t < μs - x}) ^ K := fun t ↦ by
    have hset : {θ | t < D θ} = Set.pi Set.univ (fun _ : Fin K ↦ {x | t < μs - x}) := by
      ext θ
      simp only [hD, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h k; have := le_sup' θ (mem_univ k); linarith
      · intro h
        have : univ.sup' univ_nonempty θ < μs - t :=
          (Finset.sup'_lt_iff _).2 fun k _ ↦ by linarith [h k]
        linarith
    simp only [hg, measureReal_def, hset, hP, Measure.pi_pi, prod_const, card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ measureReal_nonneg
  have hgle : ∀ t, 0 < t → g t ≤ if t ≤ s then (1 : ℝ) else Real.exp (-(1 / s) * t) := by
    intro t ht
    split_ifs with hts
    · exact measureReal_le_one
    · push Not at hts
      rw [hgK]
      set q := ρ.real {x | t < μs - x}
      have hq0 : 0 ≤ q := measureReal_nonneg
      by_cases ht1 : t ≤ 1
      · have hcompl : q = 1 - ρ.real {x | μs - x ≤ t} := by
          have : {x : ℝ | t < μs - x} = {x | μs - x ≤ t}ᶜ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
          simp only [q, this]
          exact probReal_compl_eq_one_sub (measurableSet_le (measurable_const.sub measurable_id)
            measurable_const)
        have hq : q ≤ Real.exp (-(a * t ^ β)) := by
          have := hlow t ht ht1
          have := Real.add_one_le_exp (-(a * t ^ β))
          linarith
        have hts' : 1 ≤ t / s := by rw [le_div_iff₀ hs0]; linarith
        have hpow : t / s ≤ (t / s) ^ β := by
          calc t / s = (t / s) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (t / s) ^ β := Real.rpow_le_rpow_of_exponent_le hts' hβ.le
        have hexp : (t / s) ^ β = a * K * t ^ β := by
          rw [Real.div_rpow (by linarith) hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, hsβ]
          ring
        calc q ^ K ≤ Real.exp (-(a * t ^ β)) ^ K := pow_le_pow_left₀ hq0 hq K
          _ = Real.exp (-(a * K * t ^ β)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(1 / s) * t) := by
              apply Real.exp_le_exp.2
              have : -(1 / s) * t = -(t / s) := by ring
              rw [this]
              linarith
      · push Not at ht1
        have hq : q = 0 := by
          refine le_antisymm ?_ hq0
          have hsub : {x : ℝ | t < μs - x} ⊆ (Set.Icc 0 1)ᶜ := fun x hx h ↦ by
            simp only [Set.mem_ofPred_eq] at hx
            linarith [h.1]
          calc q ≤ ρ.real (Set.Icc 0 1)ᶜ := measureReal_mono hsub (measure_ne_top _ _)
            _ = 0 := by rw [measureReal_def, hρ, ENNReal.toReal_zero]
        rw [hq, zero_pow (NeZero.ne K)]
        exact (Real.exp_pos _).le
  obtain ⟨hhint, hheq⟩ := integral_cut_exp hs0
  rw [Integrable.integral_eq_integral_meas_lt hint (hD01.mono fun θ h ↦ h.1)]
  calc ∫ t in Set.Ioi 0, g t
      ≤ ∫ t in Set.Ioi 0, (if t ≤ s then (1 : ℝ) else Real.exp (-(1 / s) * t)) :=
        integral_mono_of_nonneg (ae_of_all _ fun t ↦ hg0 t) hhint
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ hgle t ht))
    _ = (1 + Real.exp (-1)) * s := hheq

end Reservoir

/-! ### Measurability in the means -/

section Means

variable {K : ℕ} [NeZero K]

-- The expected regret of UCB is, on the box of means in `[0, 1]`, a polynomial in the means;
-- it is therefore an integrable function of the means under every law carried by the box.
private theorem integrable_regret {μs : ℝ} (n : ℕ) {P : Measure (Fin K → ℝ)}
    [IsProbabilityMeasure P] (hbox : ∀ᵐ θ ∂P, ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) :
    Integrable (fun θ : Fin K → ℝ ↦ ∫ h, ∑ t, (μs - θ (h t).1)
      ∂canonicalLaw (bernoulliEnvironment θ) (ucb (1 / (n : ℝ) ^ 2)) n) P := by
  set π : Policy K := ucb (1 / (n : ℝ) ^ 2) with hπ
  choose C hC0 hC using fun h : Fin n → Fin K × Bool ↦ exists_atom_eq π h
  set G : (Fin K → ℝ) → ℝ := fun θ ↦ ∑ h : Fin n → Fin K × Bool,
    C h * lik θ h * ∑ t, (μs - θ (emb h t).1) with hG
  have hGm : Measurable G := by
    refine Finset.measurable_sum _ fun h _ ↦ ?_
    refine (measurable_const.mul ?_).mul (Finset.measurable_sum _ fun t _ ↦
      measurable_const.sub (measurable_pi_apply _))
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).pow_const _).mul ((measurable_const.sub
        (measurable_pi_apply i)).pow_const _)
  have hRG : ∀ θ : Fin K → ℝ, (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) →
      ∫ h, ∑ t, (μs - θ (h t).1) ∂canonicalLaw (bernoulliEnvironment θ) π n = G θ := by
    intro θ hθ
    rw [integral_eq_sum π θ hθ]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hC h θ hθ]
  have hbound : ∀ θ : Fin K → ℝ, (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) →
      ‖∫ h, ∑ t, (μs - θ (h t).1) ∂canonicalLaw (bernoulliEnvironment θ) π n‖ ≤
        n * (|μs| + 1) := by
    intro θ hθ
    have := norm_integral_le_of_norm_le_const (μ := canonicalLaw (bernoulliEnvironment θ) π n)
      (f := fun h : History K n ↦ ∑ t, (μs - θ (h t).1)) (C := n * (|μs| + 1))
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ t, (μs - θ (h t).1)| ≤ ∑ t, |μs - θ (h t).1| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin n, (|μs| + 1) := sum_le_sum fun t _ ↦ by
              have := hθ (h t).1
              calc |μs - θ (h t).1| ≤ |μs| + |θ (h t).1| := abs_sub _ _
                _ ≤ |μs| + 1 := by rw [abs_of_nonneg this.1]; linarith [this.2]
          _ = n * (|μs| + 1) := by simp; ring)
    simpa using this
  refine (integrable_const (n * (|μs| + 1))).mono' ?_ (hbox.mono fun θ hθ ↦ hbound θ hθ)
  exact hGm.aestronglyMeasurable.congr (hbox.mono fun θ hθ ↦ (hRG θ hθ).symm)

end Means

/-! ### Constants -/

-- `2n (1 + e^{-1}) (aK)^{-1/β} + 3K + 64 log n · K (1 + b/(β - 1)) ≤ C n^{β/(1+β)} log n`.
private theorem arith_final {n K : ℕ} {a b β : ℝ} (hn : 2 ≤ n) (hβ : 1 < β) (ha : 0 < a)
    (hb : 0 ≤ b) (hK : K = ⌈(n : ℝ) ^ (β / (1 + β))⌉₊) :
    2 * n * ((1 + Real.exp (-1)) * (a * K) ^ (-(1 / β))) +
        K * (3 + 64 * Real.log n * (1 + b / (β - 1))) ≤
      (4 * a ^ (-(1 / β)) + 9 + 128 * (1 + b / (β - 1))) * (n : ℝ) ^ (β / (1 + β)) *
        Real.log n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hβ0 : 0 < β := by linarith
  set x := (n : ℝ) ^ (β / (1 + β)) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by positivity)
  have hKx : x ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * x := by
    rw [hK]
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    linarith
  have hL : (0.6931471803 : ℝ) < Real.log n :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hnR)
  have he : Real.exp (-1) ≤ 371 / 1000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  -- `n (aK)^{-1/β} ≤ a^{-1/β} x`.
  have hpow : (n : ℝ) * (a * K) ^ (-(1 / β)) ≤ a ^ (-(1 / β)) * x := by
    have h1 : (a * K) ^ (-(1 / β)) ≤ (a * x) ^ (-(1 / β)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hKx ha.le)
        (by have : 0 < 1 / β := by positivity
            linarith)
    have h2 : (a * x) ^ (-(1 / β)) = a ^ (-(1 / β)) * (n : ℝ) ^ (-(1 / (1 + β))) := by
      rw [Real.mul_rpow ha.le (by linarith), hx, ← Real.rpow_mul hn0.le]
      congr 2
      field_simp
    have h3 : (n : ℝ) * (n : ℝ) ^ (-(1 / (1 + β))) = x := by
      rw [hx]
      have e : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (n : ℝ) * (n : ℝ) ^ (-(1 / (1 + β))) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / (1 + β))) := by rw [← e]
        _ = (n : ℝ) ^ (1 + -(1 / (1 + β))) := (Real.rpow_add hn0 _ _).symm
        _ = (n : ℝ) ^ (β / (1 + β)) := by congr 1; field_simp; ring
    calc (n : ℝ) * (a * K) ^ (-(1 / β)) ≤ n * (a ^ (-(1 / β)) * (n : ℝ) ^ (-(1 / (1 + β)))) :=
          by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hn0.le
      _ = a ^ (-(1 / β)) * x := by rw [← h3]; ring
  have hA : 0 ≤ a ^ (-(1 / β)) := Real.rpow_nonneg ha.le _
  have hB : 0 ≤ 1 + b / (β - 1) := by
    have : 0 ≤ b / (β - 1) := div_nonneg hb (by linarith)
    linarith
  have hx0 : 0 ≤ x := by linarith
  have t1 : 2 * n * ((1 + Real.exp (-1)) * (a * K) ^ (-(1 / β))) ≤
      4 * a ^ (-(1 / β)) * x * Real.log n := by
    have : 2 * n * ((1 + Real.exp (-1)) * (a * K) ^ (-(1 / β))) =
        2 * (1 + Real.exp (-1)) * (n * (a * K) ^ (-(1 / β))) := by ring
    rw [this]
    have h1 : 2 * (1 + Real.exp (-1)) ≤ 4 * Real.log n := by linarith
    have h2 : 0 ≤ (n : ℝ) * (a * K) ^ (-(1 / β)) :=
      mul_nonneg hn0.le (Real.rpow_nonneg (by positivity) _)
    calc 2 * (1 + Real.exp (-1)) * (n * (a * K) ^ (-(1 / β)))
        ≤ 4 * Real.log n * (a ^ (-(1 / β)) * x) :=
          mul_le_mul h1 hpow h2 (by linarith)
      _ = 4 * a ^ (-(1 / β)) * x * Real.log n := by ring
  have t2 : (K : ℝ) * 3 ≤ 9 * x * Real.log n := by nlinarith
  have t3 : (K : ℝ) * (64 * Real.log n * (1 + b / (β - 1))) ≤
      128 * (1 + b / (β - 1)) * x * Real.log n := by
    have : 0 ≤ 64 * Real.log n * (1 + b / (β - 1)) := by
      have : 0 ≤ Real.log n := by linarith
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hK2 this]
  nlinarith

/-- **For $\beta > 1$, $a > 0$, $n \ge 2$ and a probability law $\rho$ on $[0, 1]$ with
$a\varepsilon^\beta \le \rho\{\theta : \mu^* - \theta \le \varepsilon\} \le b\varepsilon^\beta$ for
$0 < \varepsilon \le 1$, UCB with $\delta = 1/n^2$ on $\lceil n^{\beta/(1+\beta)} \rceil$ Bernoulli
arms with means drawn independently from $\rho$ has expected $n$-round regret against $\mu^*$ at
most an explicit constant times $n^{\beta/(1+\beta)} \log n$.** Let $\rho$ be a probability law on
$[0, 1]$, the reservoir, let $\mu^*$ be a real number, and let $\beta > 1$, $a > 0$ and $b$ satisfy
$$a \varepsilon^\beta \le \rho\{\theta : \mu^* - \theta \le \varepsilon\} \le b \varepsilon^\beta
\quad \text{for every } \varepsilon \in (0, 1].$$ Let $n \ge 2$ and $K = \lceil n^{\beta/(1+\beta)}
\rceil$. Draw the means $\theta_1, \dots, \theta_K$ independently from $\rho$, then play UCB with
$\delta = 1/n^2$ for $n$ rounds on the $K$ arms with Bernoulli rewards of means $\theta_1, \dots,
\theta_K$. Let $R(\theta) = E_\theta\big[\sum_{t < n} (\mu^* - \theta_{A_t})\big]$ be the expected
regret for given means, $A_t$ being the arm of round $t$. Then $R$ is an integrable function of the
means, and $$\int R \, d\rho^{\otimes K} \le \Big(4 a^{-1/\beta} + 9 + 128 \Big(1 + \frac{b}{\beta -
1}\Big)\Big) n^{\beta/(1+\beta)} \log n.$$ The strategy knows $n$ and $\beta$, but neither $\rho$,
$a$, $b$ nor $\mu^*$.

Source: for $\beta > 1$, Theorem 2 of Y. Wang, J.-Y. Audibert and R. Munos, *Algorithms for
Infinitely Many-Armed Bandits*, NIPS 2008, PDF p. 6 (not read; unverified), bounds the regret by $C
(\log n)\, n^{\beta/(1+\beta)}$, with a constant $C$ that is not given explicitly, for UCB-V, an
upper-confidence-bound algorithm with variance estimates, run on about $n^{\beta/(1+\beta)}$ arms
drawn from the reservoir. Derived here: the bound for UCB with $\delta = 1/n^2$ and Bernoulli arms,
the explicit constants and the integrability, with their proofs. -/
theorem randomArms_ucb_regret_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Set.Icc 0 1)ᶜ = 0) {μs β a b : ℝ} (hβ : 1 < β) (ha : 0 < a)
    (hlow : ∀ ε, 0 < ε → ε ≤ 1 → a * ε ^ β ≤ ρ.real {θ | μs - θ ≤ ε})
    (hup : ∀ ε, 0 < ε → ε ≤ 1 → ρ.real {θ | μs - θ ≤ ε} ≤ b * ε ^ β)
    {n K : ℕ} (hn : 2 ≤ n) (hK : K = ⌈(n : ℝ) ^ (β / (1 + β))⌉₊) :
    ∃ _ : NeZero K,
      let R : (Fin K → ℝ) → ℝ := fun θ ↦ ∫ h, ∑ t, (μs - θ (h t).1)
        ∂canonicalLaw (bernoulliEnvironment θ) (ucb (1 / (n : ℝ) ^ 2)) n
      Integrable R (Measure.pi fun _ ↦ ρ) ∧
        ∫ θ, R θ ∂Measure.pi (fun _ ↦ ρ) ≤
          (4 * a ^ (-(1 / β)) + 9 + 128 * (1 + b / (β - 1))) * (n : ℝ) ^ (β / (1 + β)) *
            Real.log n := by
  have hK0 : NeZero K := by
    refine ⟨?_⟩
    rw [hK]
    exact (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)).ne'
  refine ⟨hK0, ?_⟩
  intro R
  -- `0 ≤ b`, from the two bounds at `ε = 1`
  have hb : 0 ≤ b := by
    have h := (hlow 1 one_pos le_rfl).trans (hup 1 one_pos le_rfl)
    rw [Real.one_rpow, mul_one, mul_one] at h
    linarith
  -- the means are at most `μs`, from the upper bound as `ε → 0`
  have hθ : ∀ᵐ θ ∂ρ, θ ≤ μs := by
    have h0 : ρ.real {θ | μs < θ} ≤ 0 := by
      have ht : Filter.Tendsto (fun ε : ℝ ↦ b * ε ^ β) (𝓝[>] 0) (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const 0 β (Or.inr (by linarith))).const_mul b).tendsto
        rw [Real.zero_rpow (by linarith), mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      refine (measureReal_mono fun θ h ↦ ?_).trans (hup ε hε.1 hε.2)
      have h : μs < θ := h
      show μs - θ ≤ ε
      linarith [hε.1]
    rw [ae_iff]
    simp only [not_le]
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  -- `μs ≤ 1`: otherwise all gaps are at least `μs - 1 > 0`, against the lower bound
  have hμs : μs ≤ 1 := by
    by_contra! hc
    have hε0 : 0 < min 1 ((μs - 1) / 2) := lt_min one_pos (by linarith)
    have hnull : ρ.real {θ | μs - θ ≤ min 1 ((μs - 1) / 2)} = 0 := by
      rw [measureReal_def, measure_mono_null (fun θ hθ' ↦ ?_) hρ, ENNReal.toReal_zero]
      have h1 : μs - θ ≤ (μs - 1) / 2 := le_trans hθ' (min_le_right _ _)
      exact fun h ↦ by linarith [h.2]
    linarith [hlow _ hε0 (min_le_left _ _), mul_pos ha (Real.rpow_pos_of_pos hε0 β)]
  set P := Measure.pi fun _ : Fin K ↦ ρ with hP
  have h01 : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hρ
  have hcoord : ∀ᵐ θ ∂P, ∀ k, 0 ≤ θ k ∧ θ k ≤ μs := by
    rw [ae_all_iff]
    intro k
    have hx : ∀ᵐ x ∂ρ, 0 ≤ x ∧ x ≤ μs := (h01.and hθ).mono fun x hx ↦ ⟨hx.1.1, hx.2⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin K ↦ ρ) (i := k)).eventually hx
  have hbox : ∀ᵐ θ ∂P, ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 :=
    hcoord.mono fun θ h k ↦ ⟨(h k).1, (h k).2.trans hμs⟩
  have hRint : Integrable R P := integrable_regret n hbox
  refine ⟨hRint, ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  obtain ⟨hDint, hD⟩ := integral_minGap_le (K := K) hρ hμs hθ hβ ha hlow
  have hΔm : ∀ k, Measurable fun θ : Fin K → ℝ ↦ μs - θ k := fun k ↦
    measurable_const.sub (measurable_pi_apply k)
  have hΔint : ∀ k, Integrable (fun θ : Fin K → ℝ ↦ μs - θ k) P := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hΔm k).aestronglyMeasurable (hcoord.mono fun θ h ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(h k).1, (h k).2])
  have hMm : Measurable fun x : ℝ ↦ min (μs - x)⁻¹ (n : ℝ) :=
    ((measurable_const.sub measurable_id).inv).min measurable_const
  have hMint : ∀ k, Integrable (fun θ : Fin K → ℝ ↦ min (μs - θ k)⁻¹ (n : ℝ)) P := fun k ↦
    (integrable_const (n : ℝ)).mono' (hMm.comp (measurable_pi_apply k)).aestronglyMeasurable
      (hcoord.mono fun θ h ↦ by
        have h0 : 0 ≤ min (μs - θ k)⁻¹ (n : ℝ) :=
          le_min (inv_nonneg.2 (sub_nonneg.2 (h k).2)) (Nat.cast_nonneg n)
        rw [Real.norm_of_nonneg h0]
        exact min_le_right _ _)
  set B : (Fin K → ℝ) → ℝ := fun θ ↦ 2 * n * (μs - univ.sup' univ_nonempty θ) +
    ∑ k, (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ n) with hB
  have hBint : Integrable B P :=
    (hDint.const_mul _).add (integrable_finsetSum _ fun k _ ↦
      ((hΔint k).const_mul _).add ((hMint k).const_mul _))
  have hle : R ≤ᵐ[P] B := hcoord.mono fun θ h ↦ regret_le_of_means hn θ h hμs
  have hΔ1 : ∀ k, ∫ θ, (μs - θ k) ∂P ≤ 1 := fun k ↦ by
    calc ∫ θ, (μs - θ k) ∂P ≤ ∫ _θ, (1 : ℝ) ∂P :=
          integral_mono_ae (hΔint k) (integrable_const _) (hcoord.mono fun θ h ↦ by
            linarith [(h k).1])
      _ = 1 := by simp
  have hM : ∀ k, ∫ θ, min (μs - θ k)⁻¹ (n : ℝ) ∂P ≤ 1 + b / (β - 1) := fun k ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin K ↦ ρ) (i := k)
      (f := fun x : ℝ ↦ min (μs - x)⁻¹ (n : ℝ)) hMm.aestronglyMeasurable]
    exact integral_min_inv_le hθ hβ hb hup (by omega)
  have hBval : ∫ θ, B θ ∂P = 2 * n * ∫ θ, (μs - univ.sup' univ_nonempty θ) ∂P +
      ∑ k, (3 * ∫ θ, (μs - θ k) ∂P + 64 * Real.log n * ∫ θ, min (μs - θ k)⁻¹ (n : ℝ) ∂P) := by
    have i1 : Integrable (fun θ : Fin K → ℝ ↦ 2 * n * (μs - univ.sup' univ_nonempty θ)) P :=
      hDint.const_mul _
    have i4 : ∀ k, Integrable (fun θ : Fin K → ℝ ↦ 3 * (μs - θ k)) P := fun k ↦
      (hΔint k).const_mul _
    have i5 : ∀ k, Integrable (fun θ : Fin K → ℝ ↦ 64 * Real.log n * min (μs - θ k)⁻¹ (n : ℝ))
        P := fun k ↦ (hMint k).const_mul _
    have i2 : ∀ k, Integrable (fun θ : Fin K → ℝ ↦
        3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ (n : ℝ)) P := fun k ↦
      (i4 k).add (i5 k)
    have i3 : Integrable (fun θ : Fin K → ℝ ↦
        ∑ k, (3 * (μs - θ k) + 64 * Real.log n * min (μs - θ k)⁻¹ (n : ℝ))) P :=
      integrable_finsetSum _ fun k _ ↦ i2 k
    simp only [hB]
    rw [integral_add i1 i3, integral_const_mul, integral_finsetSum _ fun k _ ↦ i2 k]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_add (i4 k) (i5 k), integral_const_mul, integral_const_mul]
  have hfin := arith_final hn hβ ha hb hK
  calc ∫ θ, R θ ∂P ≤ ∫ θ, B θ ∂P := integral_mono_ae hRint hBint hle
    _ = _ := hBval
    _ ≤ 2 * n * ((1 + Real.exp (-1)) * (a * K) ^ (-(1 / β))) +
        ∑ _k : Fin K, (3 * 1 + 64 * Real.log n * (1 + b / (β - 1))) := by
        gcongr with k
        · exact hΔ1 k
        · exact hM k
    _ = 2 * n * ((1 + Real.exp (-1)) * (a * K) ^ (-(1 / β))) +
        K * (3 + 64 * Real.log n * (1 + b / (β - 1))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := hfin

end Cslib.MachineLearning.Bandit
