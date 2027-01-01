/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Moments.SubGaussian
import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.UCB.RegretBound
import MathlibExt.Probability.Moments.SubGaussianMaximal

/-!
# Structured UCB

In a structured bandit the means of the `K` arms are known functions `μ_i(θ)` of an unknown
parameter `θ` in a set `Θ`, which need carry no topology. Structured UCB keeps the plausible
parameters, those whose means lie within a confidence radius of the empirical means of the arms
already played, and plays an optimistic arm: one whose largest plausible mean is the largest.

* `structuredUCB_regret_le`: for every tie rule, the regret after `n` rounds is at most
  `∑_{Δ_i > 0} (8 α σ² log n / Δ_i + Δ_i) + 2 K Δ_max / (α - 2)`.
* `structuredUCB_regret_bounded`: if every parameter whose mean for arm `i⋆` is within `ε` of the
  true one makes `i⋆` strictly best, the regret is bounded in `n`, for a tie rule that plays an arm
  strictly best in every plausible parameter and played more often than the others; with a uniform
  margin between the arms, for every tie rule.

## Proof outline

The rewards are read from independent reward stacks. A round is good if the true parameter is
plausible; by Hoeffding's inequality, a round `t + 1` is bad with probability at most
`2 K t (t + 1)^{-α}`, so the expected number of bad rounds is at most `2K / (α - 2)`. In a good
round an optimistic arm `i` has `T_i Δ_i² ≤ 8 α σ² log (t + 1)`: its plausible means are at most
`μ_i(θ*) + 2 r_i`, and the true parameter gives arm `i⋆` the mean `μ_{i⋆}(θ*)`. This gives the
logarithmic bound. For the bounded regret, once `T_{i⋆} > 8 α σ² log (t + 1) / ε²` every plausible
parameter makes `i⋆` strictly best; the last good round `y` that plays another arm then satisfies
`y ≤ K + 1 + 2N + F log y`, with `N` the number of bad rounds, so `y` is bounded by a function of
`N`, and the concavity of the logarithm bounds the expectation.

## References

* [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
  Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read: Sections 3 to 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

/-! ### Counting on the run of a deterministic policy -/

section Count

variable {K : ℕ} (f : ∀ t, History K t → Fin K) (x : ℕ → Fin K → ℝ)

-- The number of plays of an arm is the number of earlier rounds that chose it.
private theorem pullCount_detRun_eq_card (i : Fin K) (n : ℕ) :
    pullCount i (detRun f x n) = ((range n).filter fun t => f t (detRun f x t) = i).card := by
  induction n with
  | zero => simp [pullCount]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

private theorem pullCount_detRun_mono (i : Fin K) {t t' : ℕ} (h : t ≤ t') :
    pullCount i (detRun f x t) ≤ pullCount i (detRun f x t') := by
  rw [pullCount_detRun_eq_card, pullCount_detRun_eq_card]
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

private theorem pullCount_detRun_succ_of_eq {i : Fin K} {t : ℕ} (h : f t (detRun f x t) = i) :
    pullCount i (detRun f x (t + 1)) = pullCount i (detRun f x t) + 1 := by
  rw [detRun_succ, pullCount_snoc]
  simp [h]

-- Rounds that play an arm, each with an earlier number of plays of that arm in `V`, are at most
-- as many as the elements of `V`.
private theorem card_le_of_pullCount_mem {i : Fin K} (S V : Finset ℕ)
    (hS : ∀ t ∈ S, f t (detRun f x t) = i ∧ pullCount i (detRun f x t) ∈ V) :
    S.card ≤ V.card := by
  have hlt : ∀ t ∈ S, ∀ t', t < t' →
      pullCount i (detRun f x t) < pullCount i (detRun f x t') := by
    intro t ht t' h
    have h1 := pullCount_detRun_succ_of_eq f x (hS t ht).1
    have h2 := pullCount_detRun_mono f x i (show t + 1 ≤ t' by omega)
    omega
  have hinj : Set.InjOn (fun t => pullCount i (detRun f x t)) S := by
    intro t ht t' ht' he
    simp only at he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd he (hlt t ht t' h).ne
    · exact absurd he (hlt t' ht' t h).ne'
  rw [← card_image_of_injOn hinj]
  exact card_le_card fun v hv => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    exact (hS t ht).2

-- Rounds that play arm `i`, each after `T` earlier plays of it with `T Δ² ≤ B`, are at most
-- `B / Δ² + 1`.
private theorem card_le_of_mul_sq_le {i : Fin K} (S : Finset ℕ) {Δ B : ℝ} (hΔ : 0 < Δ)
    (hB : 0 ≤ B)
    (hS : ∀ t ∈ S, f t (detRun f x t) = i ∧ (pullCount i (detRun f x t) : ℝ) * Δ ^ 2 ≤ B) :
    (S.card : ℝ) ≤ B / Δ ^ 2 + 1 := by
  have h := card_le_of_pullCount_mem f x (i := i) S (range (⌊B / Δ ^ 2⌋₊ + 1)) fun t ht => by
    refine ⟨(hS t ht).1, mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_))⟩
    rw [le_div_iff₀ (by positivity)]
    exact (hS t ht).2
  rw [card_range] at h
  calc (S.card : ℝ) ≤ ((⌊B / Δ ^ 2⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ B / Δ ^ 2 + 1 := by
        push_cast
        gcongr
        exact Nat.floor_le (by positivity)

-- The rounds split by arm.
private theorem card_eq_sum_arm (S : Finset ℕ) :
    S.card = ∑ i, (S.filter fun t => f t (detRun f x t) = i).card :=
  card_eq_sum_card_fiberwise fun t _ => mem_univ (f t (detRun f x t))

end Count

/-! ### Numbers -/

-- Bernoulli's inequality for a negative exponent.
private theorem one_add_mul_le_rpow_neg {z r : ℝ} (hz1 : z < 1) (hr : 0 ≤ r) :
    1 + r * z ≤ (1 - z) ^ (-r) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have h1 : Real.log (1 - z) ≤ -z := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - z by linarith)
    linarith
  have h2 : r * z ≤ Real.log (1 - z) * -r := by nlinarith
  linarith [Real.add_one_le_exp (Real.log (1 - z) * -r)]

-- One step of the comparison of a sum with an integral.
private theorem rpow_neg_le_sub {x β : ℝ} (hx : 0 < x) (hβ : 1 < β) :
    (x + 1) ^ (-β) ≤ (x ^ (1 - β) - (x + 1) ^ (1 - β)) / (β - 1) := by
  have hr : 0 < β - 1 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  set z := 1 / (x + 1) with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one hx1]; linarith
  have hB := one_add_mul_le_rpow_neg hz1 hr.le
  have hxz : x = (1 - z) * (x + 1) := by rw [hz]; field_simp; ring
  have e1 : x ^ (1 - β) = (1 - z) ^ (-(β - 1)) * (x + 1) ^ (-(β - 1)) := by
    rw [← Real.mul_rpow (by linarith) hx1.le, ← hxz]
    ring_nf
  have e2 : (x + 1) ^ (-β) = (x + 1) ^ (-(β - 1)) * z := by
    rw [hz, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx1]
    ring_nf
  have e3 : (x + 1) ^ (1 - β) = (x + 1) ^ (-(β - 1)) := by ring_nf
  have hpos : 0 < (x + 1) ^ (-(β - 1)) := Real.rpow_pos_of_pos hx1 _
  rw [e1, e2, e3, le_div_iff₀ hr]
  nlinarith

-- The comparison of a sum with an integral: `∑_{u < N} (a + u + 1) ^ (-β) ≤ a ^ (1 - β) / (β - 1)`.
private theorem sum_rpow_neg_le {β : ℝ} (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ u ∈ range N, (a + u + 1) ^ (-β) ≤ a ^ (1 - β) / (β - 1) := by
  have hr : 0 < β - 1 := by linarith
  have h : ∀ u : ℕ, (a + u + 1) ^ (-β) ≤
      ((a + (u : ℕ)) ^ (1 - β) - (a + ((u + 1 : ℕ) : ℝ)) ^ (1 - β)) / (β - 1) := by
    intro u
    have := rpow_neg_le_sub (x := a + u) (by positivity) hβ
    push_cast
    rwa [← add_assoc]
  calc ∑ u ∈ range N, (a + u + 1) ^ (-β)
      ≤ ∑ u ∈ range N, ((a + (u : ℕ)) ^ (1 - β) - (a + ((u + 1 : ℕ) : ℝ)) ^ (1 - β)) / (β - 1) :=
        sum_le_sum fun u _ => h u
    _ = (a ^ (1 - β) - (a + N) ^ (1 - β)) / (β - 1) := by
        rw [← Finset.sum_div, Finset.sum_range_sub' (fun u : ℕ => (a + (u : ℝ)) ^ (1 - β))]
        simp
    _ ≤ a ^ (1 - β) / (β - 1) := by
        gcongr
        linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ a + N by positivity) (1 - β)]

-- `∑_{t < n} t (t + 1)^{-α} ≤ 1 / (α - 2)` for `α > 2`.
private theorem sum_mul_rpow_le {α : ℝ} (hα : 2 < α) (n : ℕ) :
    ∑ t ∈ range n, (t : ℝ) * ((t : ℝ) + 1) ^ (-α) ≤ 1 / (α - 2) := by
  set g : ℕ → ℝ := fun t => (t : ℝ) * ((t : ℝ) + 1) ^ (-α) with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (by positivity) _)
  calc ∑ t ∈ range n, g t ≤ ∑ t ∈ range (n + 1), g t :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ => hg0 t
    _ = ∑ u ∈ range n, g (u + 1) := by
        rw [sum_range_succ']
        simp [hg]
    _ ≤ ∑ u ∈ range n, ((1 : ℝ) + u + 1) ^ (-(α - 1)) := by
        refine sum_le_sum fun u _ => ?_
        have hpos : (0 : ℝ) < (u : ℝ) + 2 := by positivity
        simp only [hg]
        push_cast
        rw [show (1 : ℝ) + u + 1 = (u : ℝ) + 1 + 1 by ring,
          show -(α - 1) = 1 + -α by ring, Real.rpow_add (by positivity), Real.rpow_one]
        gcongr
        linarith
    _ ≤ (1 : ℝ) ^ (1 - (α - 1)) / (α - 1 - 1) := sum_rpow_neg_le (by linarith) one_pos n
    _ = 1 / (α - 2) := by rw [Real.one_rpow]; ring_nf

-- The tangent of the logarithm at `2F`: `log y ≤ y / (2F) + log (2F) - 1`.
private theorem log_le_div_add {F y : ℝ} (hF : 0 < F) (hy : 0 < y) :
    Real.log y ≤ y / (2 * F) + Real.log (2 * F) - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / (2 * F) by positivity)
  rw [Real.log_div hy.ne' (by positivity)] at h
  linarith

-- `x log x ≥ x - 1` for `x > 0`.
private theorem sub_one_le_mul_log {x : ℝ} (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos hx
  have : x * (1 - x⁻¹) = x - 1 := by field_simp
  nlinarith

/-! ### The reward stacks -/

section Stack

variable {K : ℕ} (ν : StochasticBandit K) {σ2 : ℝ≥0}

-- Hoeffding on the stacks, for a deviation of either sign of the sum of the first `s` entries.
private theorem prob_dev_le (hν : ∀ i, HasSubgaussianMGF (fun r => r - ν.mean i) σ2 (ν.law i))
    (j : Fin K) (s : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (UCB.stackLaw ν).real {x | b ≤ |∑ k ∈ range s, x k j - s * ν.mean j|} ≤
      2 * Real.exp (-b ^ 2 / (2 * s * σ2)) := by
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_entry_sub ν j (ν.mean j)) (n := s)
    (fun m _ => UCB.hasSubgaussianMGF_entry_sub hν m j) hb
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_sub_entry ν j (ν.mean j)) (n := s)
    (fun m _ => UCB.hasSubgaussianMGF_sub_entry hν m j) hb
  have hsub : {x : ℕ → Fin K → ℝ | b ≤ |∑ k ∈ range s, x k j - s * ν.mean j|} ⊆
      {x | b ≤ ∑ k ∈ range s, (x k j - ν.mean j)} ∪
        {x | b ≤ ∑ k ∈ range s, (ν.mean j - x k j)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rw [UCB.sum_range_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rcases le_abs.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

-- A bad event of round `t + 1`: the first `s` entries of arm `j` deviate by at least the radius.
private theorem prob_bad_le (hν : ∀ i, HasSubgaussianMGF (fun r => r - ν.mean i) σ2 (ν.law i))
    (hσ : 0 < σ2) {α : ℝ} (hα : 0 ≤ α) (j : Fin K) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    (UCB.stackLaw ν).real {x | √(2 * α * σ2 * s * Real.log (t + 1)) ≤
      |∑ k ∈ range s, x k j - s * ν.mean j|} ≤ 2 * ((t : ℝ) + 1) ^ (-α) := by
  refine (prob_dev_le ν hν j s (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hσ' : (0 : ℝ) < σ2 := by exact_mod_cast hσ
  have hL : 0 ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  rw [Real.rpow_def_of_pos (by positivity), Real.sq_sqrt (by positivity)]
  congr 2
  field_simp

end Stack

/-! ### The plausible parameters -/

section Plausible

variable {K : ℕ} {Θ : Type*}

-- The plausible parameters after the history `h` of `t` rounds: for every arm `j` already played,
-- `|μ_j(θ) - S_j / T_j| < √(2 α σ² log (t + 1) / T_j)`, written without division.
private def plaus (μ : Fin K → Θ → ℝ) (α : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : History K t) : Set Θ :=
  {θ | ∀ j, pullCount j h ≠ 0 → |(pullCount j h : ℝ) * μ j θ - UCB.rewardSum j h| <
    √(2 * α * σ2 * pullCount j h * Real.log (t + 1))}

variable {μ : Fin K → Θ → ℝ} {α : ℝ} {σ2 : ℝ≥0} {θs : Θ} {t : ℕ} {h : History K t}

-- If the true parameter is plausible and arm `i` is an optimistic arm, then
-- `T_i (μ_j(θ*) - μ_i(θ*))² ≤ 8 α σ² log (t + 1)` for every arm `j` with a larger true mean.
private theorem mul_sq_le_of_optimistic (hα : 0 ≤ α) (hs : θs ∈ plaus μ α σ2 t h) {i j : Fin K}
    (harg : ∀ θ ∈ plaus μ α σ2 t h, ∀ c < μ j θ, ∃ θ' ∈ plaus μ α σ2 t h, c < μ i θ')
    (hij : μ i θs ≤ μ j θs) :
    (pullCount i h : ℝ) * (μ j θs - μ i θs) ^ 2 ≤ 8 * α * σ2 * Real.log (t + 1) := by
  have hL : 0 ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  by_cases hT : pullCount i h = 0
  · rw [hT, Nat.cast_zero, zero_mul]
    positivity
  have hTpos : (0 : ℝ) < pullCount i h := by exact_mod_cast Nat.pos_of_ne_zero hT
  set T : ℝ := ((pullCount i h : ℕ) : ℝ) with hTdef
  set r := √(2 * α * σ2 * T * Real.log ((t : ℝ) + 1)) with hr
  have hθs := abs_lt.1 (hs i hT)
  have hle : μ j θs ≤ μ i θs + 2 * r / T := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨θ', hθ', hc'⟩ := harg θs hs c hc
    have h' := abs_lt.1 (hθ' i hT)
    have h3 : T * μ i θ' < T * μ i θs + 2 * r := by linarith
    have h4 : μ i θ' < μ i θs + 2 * r / T := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hTpos]
      linarith
    linarith
  have h2 : T * (μ j θs - μ i θs) ≤ 2 * r := by
    have h5 : μ j θs - μ i θs ≤ 2 * r / T := by linarith
    calc T * (μ j θs - μ i θs) ≤ T * (2 * r / T) := mul_le_mul_of_nonneg_left h5 hTpos.le
      _ = 2 * r := by field_simp
  have h3 : (T * (μ j θs - μ i θs)) ^ 2 ≤ (2 * r) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hTpos.le (by linarith)) h2 2
  rw [mul_pow, mul_pow, hr, Real.sq_sqrt (by positivity)] at h3
  have h6 : T * (T * (μ j θs - μ i θs) ^ 2) ≤ T * (8 * α * σ2 * Real.log ((t : ℝ) + 1)) := by
    nlinarith
  exact le_of_mul_le_mul_left h6 hTpos

-- If the true parameter is plausible and `T_i > 8 α σ² log (t + 1) / e²`, then every plausible
-- parameter gives arm `i` a mean within some `ρ < e` of its true mean.
private theorem exists_lt_abs_sub_lt (hα : 0 ≤ α) (hs : θs ∈ plaus μ α σ2 t h) {i : Fin K}
    {e : ℝ} (he : 0 < e) (hT : 8 * α * σ2 / e ^ 2 * Real.log (t + 1) < pullCount i h) :
    ∃ ρ < e, ∀ θ ∈ plaus μ α σ2 t h, |μ i θ - μ i θs| < ρ := by
  have hL : 0 ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hTpos : (0 : ℝ) < pullCount i h :=
    lt_of_le_of_lt (by positivity) hT
  have hT0 : pullCount i h ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hTpos
    exact lt_irrefl _ hTpos
  set T : ℝ := ((pullCount i h : ℕ) : ℝ) with hTdef
  set r := √(2 * α * σ2 * T * Real.log ((t : ℝ) + 1)) with hr
  have he2 : 8 * α * σ2 * Real.log ((t : ℝ) + 1) < e ^ 2 * T := by
    have := mul_lt_mul_of_pos_left hT (show 0 < e ^ 2 by positivity)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
  refine ⟨2 * r / T, ?_, fun θ hθ => ?_⟩
  · have h3 : (2 * r / T) ^ 2 < e ^ 2 := by
      rw [div_pow, mul_pow, hr, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    exact abs_lt_of_sq_lt_sq' h3 he.le |>.2
  · have h1 := abs_lt.1 (hs i hT0)
    have h2 := abs_lt.1 (hθ i hT0)
    rw [lt_div_iff₀ hTpos, mul_comm, ← abs_of_pos hTpos, ← abs_mul, abs_lt]
    constructor <;> nlinarith

-- On the stacks, if no first `s ≤ t` entries of any arm deviate by the radius, the true
-- parameter is plausible after the run of `t` rounds.
private theorem mem_plaus_of_good (f : ∀ t, History K t → Fin K) (x : ℕ → Fin K → ℝ)
    (hgood : ∀ j, ∀ s ∈ (Icc 1 t : Finset ℕ), |∑ k ∈ range s, x k j - s * μ j θs| <
      √(2 * α * σ2 * s * Real.log (t + 1))) :
    θs ∈ plaus μ α σ2 t (detRun f x t) := by
  intro j hj
  have hs : pullCount j (detRun f x t) ∈ (Icc 1 t : Finset ℕ) :=
    mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hj, pullCount_le _ _⟩
  rw [UCB.rewardSum_detRun, abs_sub_comm]
  exact hgood j _ hs

-- The rounds of the run whose true parameter is not plausible: each is counted by a deviation of
-- some arm `j` over its first `s ≤ t` entries.
private theorem card_bad_le (f : ∀ t, History K t → Fin K) (x : ℕ → Fin K → ℝ) (n : ℕ)
    [DecidablePred fun t => θs ∈ plaus μ α σ2 t (detRun f x t)] :
    (((range n).filter fun t => θs ∉ plaus μ α σ2 t (detRun f x t)).card : ℝ) ≤
      ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin K → ℝ |
        √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
          |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator 1 x := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun t _ _ => sum_nonneg fun j _ => sum_nonneg fun s _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hbad := (mem_filter.1 ht).2
  have hex : ∃ j, ∃ s ∈ (Icc 1 t : Finset ℕ), √(2 * α * σ2 * s * Real.log (t + 1)) ≤
      |∑ k ∈ range s, x k j - s * μ j θs| := by
    by_contra hne
    push Not at hne
    exact hbad (mem_plaus_of_good f x hne)
  obtain ⟨j, s, hs, hjs⟩ := hex
  calc (((1 : ℕ)) : ℝ) = {y : ℕ → Fin K → ℝ | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
        |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator 1 x := by
        rw [Set.indicator_of_mem (show x ∈ {y : ℕ → Fin K → ℝ |
          √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
            |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|} from hjs)]
        simp
    _ ≤ ∑ s ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin K → ℝ |
        √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
          |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator 1 x :=
        single_le_sum (f := fun s => {y : ℕ → Fin K → ℝ |
          √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
            |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x)
          (fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hs
    _ ≤ _ := single_le_sum (f := fun j => ∑ s ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin K → ℝ |
          √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
            |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x)
          (fun j _ => sum_nonneg fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (mem_univ j)

end Plausible

/-! ### Pathwise bounds -/

section Pathwise

variable {K : ℕ} (f : ∀ t, History K t → Fin K) (x : ℕ → Fin K → ℝ)

-- The plays of arm `i` split into the rounds where `G` holds and the others.
private theorem pullCount_split (G : ℕ → Prop) [DecidablePred G] (i : Fin K) (n : ℕ) :
    (pullCount i (detRun f x n) : ℝ) =
      ((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card +
        ((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card := by
  rw [pullCount_detRun_eq_card, ← filter_filter, ← filter_filter,
    ← card_filter_add_card_filter_not (s := (range n).filter fun t => f t (detRun f x t) = i) G]
  push_cast
  rfl

-- The rounds where `G` fails, split by arm.
private theorem sum_card_bad (G : ℕ → Prop) [DecidablePred G] (n : ℕ) :
    ∑ i, (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ) =
      ((range n).filter fun t => ¬ G t).card := by
  rw [card_eq_sum_arm f x ((range n).filter fun t => ¬ G t)]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [filter_filter]
  congr 2
  ext t
  simp only [mem_filter]
  tauto

variable [NeZero K]

-- The pathwise bound behind the logarithmic regret: if every play of an arm `i` with `Δ_i > 0`
-- at a round `t + 1` where `G` holds has `T_i Δ_i² ≤ A log (t + 1)`, then
-- `∑_i Δ_i T_i(n) ≤ ∑_{Δ_i > 0} (A log n / Δ_i + Δ_i) + Δ_max N`, where `N` bounds the number of
-- rounds where `G` fails.
private theorem pathwise_log (n : ℕ) (Δ : Fin K → ℝ) (hΔ : ∀ i, 0 ≤ Δ i) (G : ℕ → Prop)
    [DecidablePred G] {A : ℝ} (hA : 0 ≤ A)
    (h1 : ∀ t < n, G t → ∀ i, 0 < Δ i → f t (detRun f x t) = i →
      (pullCount i (detRun f x t) : ℝ) * Δ i ^ 2 ≤ A * Real.log (t + 1))
    {Nb : ℝ} (hNb : (((range n).filter fun t => ¬ G t).card : ℝ) ≤ Nb) :
    ∑ i, Δ i * pullCount i (detRun f x n) ≤
      ∑ i ∈ univ.filter (fun i => 0 < Δ i), (A * Real.log n / Δ i + Δ i) +
        univ.sup' univ_nonempty Δ * Nb := by
  set D := univ.sup' univ_nonempty Δ with hDdef
  have hD : ∀ i, Δ i ≤ D := fun i => le_sup' Δ (mem_univ i)
  have hD0 : 0 ≤ D := (hΔ 0).trans (hD 0)
  have hlogn : ∀ t < n, Real.log ((t : ℝ) + 1) ≤ Real.log n := fun t ht =>
    Real.log_le_log (by positivity) (by exact_mod_cast ht)
  have hgood : ∀ i, Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) ≤
      if 0 < Δ i then A * Real.log n / Δ i + Δ i else 0 := by
    intro i
    split_ifs with hi
    · have hc := card_le_of_mul_sq_le f x (i := i)
        ((range n).filter fun t => f t (detRun f x t) = i ∧ G t) hi
        (mul_nonneg hA (Real.log_natCast_nonneg n)) fun t ht => by
          obtain ⟨htn, hf, hG⟩ := mem_filter.1 ht |> fun h => And.intro h.1 h.2
          exact ⟨hf, (h1 t (mem_range.1 htn) hG i hi hf).trans
            (mul_le_mul_of_nonneg_left (hlogn t (mem_range.1 htn)) hA)⟩
      calc Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ)
          ≤ Δ i * (A * Real.log n / Δ i ^ 2 + 1) := mul_le_mul_of_nonneg_left hc hi.le
        _ = A * Real.log n / Δ i + Δ i := by field_simp
    · have : Δ i = 0 := le_antisymm (not_lt.1 hi) (hΔ i)
      simp [this]
  calc ∑ i, Δ i * pullCount i (detRun f x n)
      = ∑ i, (Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) +
          Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [pullCount_split f x G i n, mul_add]
    _ ≤ ∑ i, ((if 0 < Δ i then A * Real.log n / Δ i + Δ i else 0) +
          D * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)) :=
        sum_le_sum fun i _ => add_le_add (hgood i)
          (mul_le_mul_of_nonneg_right (hD i) (Nat.cast_nonneg _))
    _ = ∑ i ∈ univ.filter (fun i => 0 < Δ i), (A * Real.log n / Δ i + Δ i) +
          D * (((range n).filter fun t => ¬ G t).card : ℝ) := by
        rw [sum_add_distrib, sum_filter, ← mul_sum, sum_card_bad f x G n]
    _ ≤ _ := by gcongr

-- The pathwise bound behind the bounded regret. Suppose that every play of an arm `i ≠ i⋆` at a
-- round `t + 1` where `G` holds has `T_i Δ_i² ≤ A log (t + 1)`, and that at such a round arm `i⋆`
-- is played once `T_{i⋆} > E log (t + 1)` and `T_{i⋆} > T_i` for every `i ≠ i⋆`. With
-- `F = ∑_{i ≠ i⋆} 2A / Δ_i² + E` and `N` a bound on the number of rounds where `G` fails, the last
-- round `y` where `G` holds and another arm is played satisfies `y ≤ K + 1 + 2N + F log y`, hence
-- `y ≤ 2 (K + 1 + 2N) + 2 F log (2 F)`.
private theorem pathwise_bounded (n : ℕ) (istar : Fin K) (Δ : Fin K → ℝ) (hΔs : Δ istar = 0)
    (hΔ : ∀ i ≠ istar, 0 < Δ i) (G : ℕ → Prop) [DecidablePred G] {A E : ℝ} (hA : 0 ≤ A)
    (hE : 0 < E)
    (h1 : ∀ t < n, G t → ∀ i ≠ istar, f t (detRun f x t) = i →
      (pullCount i (detRun f x t) : ℝ) * Δ i ^ 2 ≤ A * Real.log (t + 1))
    (h2 : ∀ t < n, G t → E * Real.log (t + 1) < pullCount istar (detRun f x t) →
      (∀ i ≠ istar, pullCount i (detRun f x t) < pullCount istar (detRun f x t)) →
      f t (detRun f x t) = istar)
    {Nb : ℝ} (hNb : (((range n).filter fun t => ¬ G t).card : ℝ) ≤ Nb) :
    ∑ i, Δ i * pullCount i (detRun f x n) ≤ univ.sup' univ_nonempty Δ * Nb +
      ∑ i ∈ univ.erase istar, (Δ i + A * Real.log (2 * (K + 1 + 2 * Nb) +
        2 * (∑ i ∈ univ.erase istar, 2 * A / Δ i ^ 2 + E) *
          Real.log (2 * (∑ i ∈ univ.erase istar, 2 * A / Δ i ^ 2 + E))) / Δ i) := by
  set F := ∑ i ∈ univ.erase istar, 2 * A / Δ i ^ 2 + E with hFdef
  set Y := 2 * (K + 1 + 2 * Nb) + 2 * F * Real.log (2 * F) with hYdef
  set D := univ.sup' univ_nonempty Δ with hDdef
  have hD : ∀ i, Δ i ≤ D := fun i => le_sup' Δ (mem_univ i)
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => by
    by_cases hi : i = istar
    · rw [hi, hΔs]
    · exact (hΔ i hi).le
  have hD0 : 0 ≤ D := (hΔ0 istar).trans (hD istar)
  have hF0 : 0 ≤ ∑ i ∈ univ.erase istar, A / Δ i ^ 2 := sum_nonneg fun i _ => by positivity
  have hF2 : ∑ i ∈ univ.erase istar, 2 * A / Δ i ^ 2 = 2 * ∑ i ∈ univ.erase istar, A / Δ i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hF : 0 < F := by rw [hFdef, hF2]; linarith
  have hNb0 : 0 ≤ Nb := (Nat.cast_nonneg _).trans hNb
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hY1 : 1 ≤ Y := by
    have := sub_one_le_mul_log (show 0 < 2 * F by positivity)
    rw [hYdef]
    nlinarith
  -- The good plays of the other arms.
  have hkey : ∃ y : ℝ, 1 ≤ y ∧ y ≤ Y ∧ ∀ i ≠ istar,
      (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) ≤
        A * Real.log y / Δ i ^ 2 + 1 := by
    set S := (range n).filter fun t => G t ∧ f t (detRun f x t) ≠ istar with hS
    by_cases hSe : S.Nonempty
    swap
    · refine ⟨1, le_rfl, hY1, fun i hi => ?_⟩
      have : ((range n).filter fun t => f t (detRun f x t) = i ∧ G t) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro t ht ⟨hf, hG⟩
        exact hSe ⟨t, mem_filter.2 ⟨ht, hG, by rw [hf]; exact hi⟩⟩
      rw [this, card_empty, Nat.cast_zero, Real.log_one, mul_zero, zero_div, zero_add]
      exact zero_le_one
    set t₁ := S.max' hSe with ht₁
    have ht₁S : t₁ ∈ S := max'_mem S hSe
    have ht₁n' : t₁ < n := mem_range.1 (mem_filter.1 ht₁S).1
    have hG₁ : G t₁ := (mem_filter.1 ht₁S).2.1
    have hf₁ : f t₁ (detRun f x t₁) ≠ istar := (mem_filter.1 ht₁S).2.2
    set y : ℝ := (t₁ : ℝ) + 1 with hy
    have hy1 : 1 ≤ y := by rw [hy]; linarith [(Nat.cast_nonneg t₁ : (0 : ℝ) ≤ t₁)]
    have hgood : ∀ i ≠ istar,
        (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) ≤
          A * Real.log y / Δ i ^ 2 + 1 := by
      intro i hi
      refine card_le_of_mul_sq_le f x (i := i) _ (hΔ i hi)
        (mul_nonneg hA (Real.log_nonneg hy1)) fun t ht => ?_
      have htn := (mem_filter.1 ht).1
      have hf := (mem_filter.1 ht).2.1
      have hG := (mem_filter.1 ht).2.2
      have htS : t ∈ S := mem_filter.2 ⟨htn, hG, by rw [hf]; exact hi⟩
      have htt₁ : t ≤ t₁ := le_max' S t htS
      refine ⟨hf, (h1 t (mem_range.1 htn) hG i hi hf).trans
        (mul_le_mul_of_nonneg_left ?_ hA)⟩
      refine Real.log_le_log (by positivity) ?_
      rw [hy]
      have : (t : ℝ) ≤ t₁ := by exact_mod_cast htt₁
      linarith
    refine ⟨y, hy1, ?_, hgood⟩
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hsum : (t₁ : ℝ) = pullCount istar (detRun f x t₁) +
        ∑ i ∈ univ.erase istar, (pullCount i (detRun f x t₁) : ℝ) := by
      rw [add_sum_erase univ (fun i => (pullCount i (detRun f x t₁) : ℝ)) (mem_univ istar)]
      exact_mod_cast (sum_pullCount (detRun f x t₁)).symm
    have hgood' : ∀ i ≠ istar,
        (((range t₁).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) ≤
          A * Real.log y / Δ i ^ 2 + 1 := by
      intro i hi
      have hsub := card_le_card (filter_subset_filter
        (fun t => f t (detRun f x t) = i ∧ G t) (range_subset_range.2 ht₁n'.le))
      exact le_trans (by exact_mod_cast hsub) (hgood i hi)
    have hbad' : ∑ i ∈ univ.erase istar,
        (((range t₁).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ) ≤ Nb := by
      calc _ ≤ ∑ i, (((range t₁).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
        _ = (((range t₁).filter fun t => ¬ G t).card : ℝ) := sum_card_bad f x G t₁
        _ ≤ (((range n).filter fun t => ¬ G t).card : ℝ) := by
            have hsub := card_le_card (filter_subset_filter (fun t => ¬ G t)
              (range_subset_range.2 ht₁n'.le))
            exact_mod_cast hsub
        _ ≤ Nb := hNb
    have hcard : ((univ.erase istar).card : ℝ) = K - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne K))]
      push_cast
      ring
    have hT : ∑ i ∈ univ.erase istar, (pullCount i (detRun f x t₁) : ℝ) ≤
        ∑ i ∈ univ.erase istar, (A * Real.log y / Δ i ^ 2 + 1) + Nb := by
      calc ∑ i ∈ univ.erase istar, (pullCount i (detRun f x t₁) : ℝ)
          = ∑ i ∈ univ.erase istar,
              ((((range t₁).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) +
              (((range t₁).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)) :=
            sum_congr rfl fun i _ => pullCount_split f x G i t₁
        _ = _ := sum_add_distrib
        _ ≤ _ := add_le_add (sum_le_sum fun i hi => hgood' i (ne_of_mem_erase hi)) hbad'
    have hsumA : ∑ i ∈ univ.erase istar, (A * Real.log y / Δ i ^ 2 + 1) =
        (∑ i ∈ univ.erase istar, A / Δ i ^ 2) * Real.log y + (K - 1) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, sum_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have hbadi : ∀ i, (((range t₁).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)
        ≤ Nb := fun i => by
      calc _ ≤ ∑ j, (((range t₁).filter fun t => f t (detRun f x t) = j ∧ ¬ G t).card : ℝ) :=
            single_le_sum (f := fun j =>
              (((range t₁).filter fun t => f t (detRun f x t) = j ∧ ¬ G t).card : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
        _ = (((range t₁).filter fun t => ¬ G t).card : ℝ) := sum_card_bad f x G t₁
        _ ≤ (((range n).filter fun t => ¬ G t).card : ℝ) := by
            have hsub := card_le_card (filter_subset_filter (fun t => ¬ G t)
              (range_subset_range.2 ht₁n'.le))
            exact_mod_cast hsub
        _ ≤ Nb := hNb
    have hstar : (pullCount istar (detRun f x t₁) : ℝ) ≤
        E * Real.log y + (∑ i ∈ univ.erase istar, A / Δ i ^ 2) * Real.log y + 1 + Nb := by
      by_cases hc1 : E * Real.log y < pullCount istar (detRun f x t₁)
      · by_cases hc2 : ∀ i ≠ istar, pullCount i (detRun f x t₁) < pullCount istar (detRun f x t₁)
        · exact absurd (h2 t₁ ht₁n' hG₁ hc1 hc2) hf₁
        · push Not at hc2
          obtain ⟨i, hi, hle⟩ := hc2
          have h3 : (pullCount istar (detRun f x t₁) : ℝ) ≤ pullCount i (detRun f x t₁) := by
            exact_mod_cast hle
          rw [pullCount_split f x G i t₁] at h3
          have h4 := hgood' i hi
          have h5 : A * Real.log y / Δ i ^ 2 ≤
              (∑ j ∈ univ.erase istar, A / Δ j ^ 2) * Real.log y := by
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => A / Δ j ^ 2)
              (fun j _ => by positivity) (mem_erase.2 ⟨hi, mem_univ i⟩)) hlogy0
          have h6 := hbadi i
          have h7 : 0 ≤ E * Real.log y := by positivity
          linarith
      · push Not at hc1
        have : 0 ≤ (∑ i ∈ univ.erase istar, A / Δ i ^ 2) * Real.log y := by positivity
        linarith
    have hrec : y ≤ K + 1 + 2 * Nb + F * Real.log y := by
      rw [hFdef, add_mul, hF2]
      linarith
    have hlog := log_le_div_add hF (by linarith : 0 < y)
    have h3 : F * Real.log y ≤ F * (y / (2 * F) + Real.log (2 * F) - 1) :=
      mul_le_mul_of_nonneg_left hlog hF.le
    have e : F * (y / (2 * F) + Real.log (2 * F) - 1) = y / 2 + F * Real.log (2 * F) - F := by
      field_simp
    rw [hYdef]
    nlinarith
  obtain ⟨y, hy1, hyY, hgood⟩ := hkey
  have hlogy : Real.log y ≤ Real.log Y := Real.log_le_log (by linarith) hyY
  calc ∑ i, Δ i * pullCount i (detRun f x n)
      = ∑ i, (Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) +
          Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [pullCount_split f x G i n, mul_add]
    _ = ∑ i, Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ) +
          ∑ i, Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ) :=
        sum_add_distrib
    _ ≤ ∑ i ∈ univ.erase istar, (Δ i + A * Real.log Y / Δ i) + D * Nb := by
        apply add_le_add
        · rw [← add_sum_erase _ _ (mem_univ istar), hΔs, zero_mul, zero_add]
          refine sum_le_sum fun i hi => ?_
          have hi' := ne_of_mem_erase hi
          have hΔi := hΔ i hi'
          calc Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ G t).card : ℝ)
              ≤ Δ i * (A * Real.log y / Δ i ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left (hgood i hi') hΔi.le
            _ = Δ i + A * Real.log y / Δ i := by field_simp; ring
            _ ≤ Δ i + A * Real.log Y / Δ i := by gcongr
        · calc ∑ i, Δ i * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ)
              ≤ ∑ i, D * (((range n).filter fun t => f t (detRun f x t) = i ∧ ¬ G t).card : ℝ) :=
                sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hD i) (Nat.cast_nonneg _)
            _ = D * (((range n).filter fun t => ¬ G t).card : ℝ) := by
                rw [← mul_sum, sum_card_bad f x G n]
            _ ≤ D * Nb := mul_le_mul_of_nonneg_left hNb hD0
    _ = _ := by ring

end Pathwise

/-! ### Expectations -/

-- The sum of the first `s` entries of the stack of arm `j` is measurable.
private theorem measurable_stackSum {K : ℕ} (j : Fin K) (s : ℕ) :
    Measurable fun y : ℕ → Fin K → ℝ => ∑ k ∈ range s, y k j :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply j).comp (measurable_pi_apply k)

section Expectation

variable {K : ℕ} (ν : StochasticBandit K) {σ2 : ℝ≥0}

-- A deterministic policy given by point masses: its choices are measurable.
private theorem measurable_of_kernel {π : Policy K} {f : ∀ t, History K t → Fin K}
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (t : ℕ) : Measurable (f t) := by
  refine measurable_to_countable' fun i => ?_
  have e : f t ⁻¹' {i} = (fun h => π.kernel t h {i}) ⁻¹' {1} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hπ,
      Measure.dirac_apply' _ (measurableSet_singleton i), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    split_ifs with hi <;> simp [hi]
  rw [e]
  exact (Kernel.measurable_coe (π.kernel t) (measurableSet_singleton i))
    (measurableSet_singleton 1)

-- The number of plays of an arm, on the stacks, is integrable.
private theorem integrable_pullCount_detRun {f : ∀ t, History K t → Fin K}
    (hf : ∀ t, Measurable (f t)) (i : Fin K) (n : ℕ) :
    Integrable (fun x : ℕ → Fin K → ℝ => (pullCount i (detRun f x n) : ℝ)) (UCB.stackLaw ν) :=
  (integrable_const (n : ℝ)).mono' ((measurable_of_countable Nat.cast).comp
    ((measurable_pullCount i).comp (measurable_detRun hf n))).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le i _)

-- The regret of a deterministic policy, on the stacks.
private theorem regret_eq_integral [NeZero K] (hfin : ν.HasFiniteMeans) (π : Policy K)
    {f : ∀ t, History K t → Fin K} (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (n : ℕ) :
    regret ν π n = ∫ x, ∑ i, (ν.maxMean - ν.mean i) * (pullCount i (detRun f x n) : ℝ)
      ∂UCB.stackLaw ν := by
  have hf := measurable_of_kernel hπ
  have hk : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t) := fun t => by
    ext1 h
    rw [Kernel.deterministic_apply, hπ]
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin n,
    integral_finsetSum _ fun i _ => (integrable_pullCount_detRun ν hf i n).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_canonicalLaw_eq_integral_detRun ν π hf hk n
    (g := fun h => (pullCount i h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]

-- The expected number of deviations is at most `2K / (α - 2)`.
private theorem integral_bad_le (hν : ∀ i, HasSubgaussianMGF (fun r => r - ν.mean i) σ2 (ν.law i))
    (hσ : 0 < σ2) {α : ℝ} (hα : 2 < α) (m : Fin K → ℝ) (hm : ∀ j, m j = ν.mean j) (n : ℕ) :
    Integrable (fun x => ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
      {y : ℕ → Fin K → ℝ | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
        |∑ k ∈ range s, y k j - (s : ℕ) * m j|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x)
      (UCB.stackLaw ν) ∧
    ∫ x, ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
      {y : ℕ → Fin K → ℝ | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
        |∑ k ∈ range s, y k j - (s : ℕ) * m j|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x
      ∂UCB.stackLaw ν ≤ 2 * K / (α - 2) := by
  set E : ℕ → Fin K → ℕ → Set (ℕ → Fin K → ℝ) := fun t j s =>
    {y | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤ |∑ k ∈ range s, y k j - (s : ℕ) * m j|}
    with hE
  have hEm : ∀ t j s, MeasurableSet (E t j s) := fun t j s =>
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_stackSum j s).sub_const _))
  have hI : ∀ t j s, Integrable ((E t j s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ))
      (UCB.stackLaw ν) := fun t j s => (integrable_const (1 : ℝ)).indicator (hEm t j s)
  have hI2 : ∀ t j, Integrable (fun x => ∑ s ∈ (Icc 1 t : Finset ℕ),
      (E t j s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x) (UCB.stackLaw ν) := fun t j =>
    integrable_finsetSum _ fun s _ => hI t j s
  have hI3 : ∀ t, Integrable (fun x => ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
      (E t j s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x) (UCB.stackLaw ν) := fun t =>
    integrable_finsetSum _ fun j _ => hI2 t j
  refine ⟨integrable_finsetSum _ fun t _ => hI3 t, ?_⟩
  have hP : ∀ t j s, 1 ≤ s → (UCB.stackLaw ν).real (E t j s) ≤ 2 * ((t : ℝ) + 1) ^ (-α) :=
    fun t j s hs => by
      have := prob_bad_le ν hν hσ (by linarith : (0 : ℝ) ≤ α) j hs t
      simp only [hE, hm]
      exact this
  calc ∫ x, ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
        (E t j s).indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x ∂UCB.stackLaw ν
      = ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ), (UCB.stackLaw ν).real (E t j s) := by
        rw [integral_finsetSum _ fun t _ => hI3 t]
        refine sum_congr rfl fun t _ => ?_
        rw [integral_finsetSum _ fun j _ => hI2 t j]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun s _ => hI t j s]
        exact sum_congr rfl fun s _ => integral_indicator_one (hEm t j s)
    _ ≤ ∑ t ∈ range n, ∑ _j : Fin K, ∑ _s ∈ (Icc 1 t : Finset ℕ), 2 * ((t : ℝ) + 1) ^ (-α) :=
        sum_le_sum fun t _ => sum_le_sum fun j _ => sum_le_sum fun s hs =>
          hP t j s (mem_Icc.1 hs).1
    _ = 2 * K * ∑ t ∈ range n, (t : ℝ) * ((t : ℝ) + 1) ^ (-α) := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_const, sum_const, Nat.card_Icc, card_univ, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul]
        simp only [add_tsub_cancel_right]
        ring
    _ ≤ 2 * K * (1 / (α - 2)) := by
        gcongr
        exact sum_mul_rpow_le hα n
    _ = 2 * K / (α - 2) := by ring

end Expectation

/-! ### The regret bounds -/

-- The setting: the means of the arms are the true means, the rewards are sub-Gaussian around
-- them, and the means are finite.
private theorem setting {K : ℕ} {Θ : Type*} (μ : Fin K → Θ → ℝ) (θs : Θ) (ν : StochasticBandit K)
    {σ2 : ℝ≥0} (hν : ∀ i, HasSubgaussianMGF (fun x => x - μ i θs) σ2 (ν.law i)) :
    (∀ i, ν.mean i = μ i θs) ∧
      (∀ i, HasSubgaussianMGF (fun r => r - ν.mean i) σ2 (ν.law i)) ∧ ν.HasFiniteMeans := by
  have hint : ∀ i, Integrable (fun x : ℝ => x) (ν.law i) := fun i =>
    ((hν i).integrable.add (integrable_const (μ i θs))).congr (ae_of_all _ fun r => by simp)
  have hmean : ∀ i, ν.mean i = μ i θs := fun i => by
    have h0 := (hν i).integral_eq_zero
    rw [integral_sub (hint i) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h0
    unfold StochasticBandit.mean
    linarith
  exact ⟨hmean, fun i => by rw [hmean]; exact hν i, hint⟩

-- The tangent of the logarithm at `c`: `log y ≤ log c + y / c - 1`.
private theorem log_le_log_add {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / c by positivity)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

-- The bounded regret, when arm `i⋆` is played at every round where the true parameter is
-- plausible, `T_{i⋆} > E log (t + 1)` and `T_{i⋆} > T_i` for every `i ≠ i⋆`.
private theorem regret_le_of_play {K : ℕ} [NeZero K] {Θ : Type*} (μ : Fin K → Θ → ℝ) (θs : Θ)
    (ν : StochasticBandit K) {σ2 : ℝ≥0} (hσ : 0 < σ2)
    (hν : ∀ i, HasSubgaussianMGF (fun x => x - μ i θs) σ2 (ν.law i)) {α : ℝ} (hα : 2 < α)
    (π : Policy K) (f : ∀ t, History K t → Fin K)
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (istar : Fin K)
    (hbest : ∀ i ≠ istar, μ i θs < μ istar θs)
    (harg : ∀ t (h : History K t) j, ∀ θ ∈ plaus μ α σ2 t h, ∀ c < μ j θ,
      ∃ θ' ∈ plaus μ α σ2 t h, c < μ (f t h) θ')
    {E : ℝ} (hE : 0 < E)
    (hplay : ∀ t (h : History K t), θs ∈ plaus μ α σ2 t h →
      E * Real.log (t + 1) < pullCount istar h →
      (∀ i ≠ istar, pullCount i h < pullCount istar h) → f t h = istar) (n : ℕ) :
    regret ν π n ≤ 2 * K * univ.sup' univ_nonempty (fun i => μ istar θs - μ i θs) / (α - 2) +
      ∑ i ∈ univ.erase istar, ((μ istar θs - μ i θs) + 8 * α * σ2 *
        Real.log (2 * K + 2 + 8 * K / (α - 2) +
          2 * (∑ j ∈ univ.erase istar, 16 * α * σ2 / (μ istar θs - μ j θs) ^ 2 + E) *
            Real.log (2 * (∑ j ∈ univ.erase istar, 16 * α * σ2 / (μ istar θs - μ j θs) ^ 2 + E)))
          / (μ istar θs - μ i θs)) := by
  obtain ⟨hmean, hν', hfin⟩ := setting μ θs ν hν
  have hα0 : (0 : ℝ) ≤ α := by linarith
  set Δ : Fin K → ℝ := fun i => μ istar θs - μ i θs with hΔdef
  have hΔs : Δ istar = 0 := sub_self _
  have hΔ : ∀ i ≠ istar, 0 < Δ i := fun i hi => sub_pos.2 (hbest i hi)
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => by
    by_cases hi : i = istar
    · rw [hi, hΔs]
    · exact (hΔ i hi).le
  have hmax : ν.maxMean = μ istar θs := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (by rw [← hmean]; exact ν.mean_le_maxMean _)
    rw [hmean]
    exact sub_nonneg.1 (hΔ0 i)
  have hgap : ∀ i, ν.maxMean - ν.mean i = Δ i := fun i => by rw [hmax, hmean]
  set A : ℝ := 8 * α * σ2 with hAdef
  have hA : 0 ≤ A := by positivity
  set F := ∑ j ∈ univ.erase istar, 16 * α * σ2 / Δ j ^ 2 + E with hFdef
  have hFA : ∑ j ∈ univ.erase istar, 2 * A / Δ j ^ 2 + E = F := by
    rw [hFdef]
    congr 1
    exact sum_congr rfl fun j _ => by rw [hAdef]; ring
  have hF0 : 0 ≤ ∑ j ∈ univ.erase istar, 16 * α * σ2 / Δ j ^ 2 :=
    sum_nonneg fun i _ => by positivity
  have hF : 0 < F := by rw [hFdef]; linarith
  set Nbar : ℝ := 2 * K / (α - 2) with hNbar
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hNbar0 : 0 ≤ Nbar := by rw [hNbar]; exact div_nonneg (by positivity) (by linarith)
  have hFlog := sub_one_le_mul_log (show 0 < 2 * F by positivity)
  set c₀ : ℝ := 2 * K + 2 + 8 * K / (α - 2) + 2 * F * Real.log (2 * F) with hc₀
  have hc₀N : c₀ = 2 * (K + 1 + 2 * Nbar) + 2 * F * Real.log (2 * F) := by
    rw [hc₀, hNbar]
    ring
  have hc₀pos : 0 < c₀ := by rw [hc₀N]; nlinarith
  set D := univ.sup' univ_nonempty Δ with hDdef
  have hD0 : 0 ≤ D := (hΔ0 istar).trans (le_sup' Δ (mem_univ istar))
  -- The regret on the stacks and the pathwise bound.
  rw [regret_eq_integral ν hfin π hπ n]
  simp_rw [hgap]
  set Nx : (ℕ → Fin K → ℝ) → ℝ := fun x => ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
    {y : ℕ → Fin K → ℝ | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
      |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x
    with hNx
  obtain ⟨hNint, hNle⟩ := integral_bad_le ν hν' hσ hα (fun j => μ j θs)
    (fun j => (hmean j).symm) n
  set a : ℝ := ∑ i ∈ univ.erase istar,
    (Δ i + A * (Real.log c₀ - 4 * Nbar / c₀) / Δ i) with ha
  set b : ℝ := D + ∑ i ∈ univ.erase istar, 4 * A / (c₀ * Δ i) with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 ≤ ∑ i ∈ univ.erase istar, 4 * A / (c₀ * Δ i) := sum_nonneg fun i hi => by
      have := hΔ i (ne_of_mem_erase hi)
      positivity
    linarith
  have hpath : ∀ x, ∑ i, Δ i * (pullCount i (detRun f x n) : ℝ) ≤ a + b * Nx x := by
    intro x
    classical
    have hN0 : 0 ≤ Nx x := sum_nonneg fun t _ => sum_nonneg fun j _ => sum_nonneg fun s _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h := pathwise_bounded f x n istar Δ hΔs hΔ
      (fun t => θs ∈ plaus μ α σ2 t (detRun f x t)) hA hE
      (fun t _ hG i hi hfi => by
        have h' := mul_sq_le_of_optimistic hα0 hG (i := i) (j := istar)
          (fun θ hθ c hc => by rw [← hfi]; exact harg t _ istar θ hθ c hc) (hbest i hi).le
        exact h')
      (fun t _ hG hT hT' => hplay t _ hG hT hT') (card_bad_le f x n)
    rw [hFA] at h
    refine h.trans ?_
    set Y := 2 * (K + 1 + 2 * Nx x) + 2 * F * Real.log (2 * F) with hY
    have hYpos : 0 < Y := by rw [hY]; nlinarith
    have hlogY := log_le_log_add hYpos hc₀pos
    have hYc : Y / c₀ - 1 = 4 * (Nx x - Nbar) / c₀ := by
      rw [div_sub_one hc₀pos.ne']
      congr 1
      rw [hY, hc₀N]
      ring
    calc D * Nx x + ∑ i ∈ univ.erase istar, (Δ i + A * Real.log Y / Δ i)
        ≤ D * Nx x + ∑ i ∈ univ.erase istar,
            (Δ i + A * (Real.log c₀ + 4 * (Nx x - Nbar) / c₀) / Δ i) := by
          gcongr with i hi
          · exact (hΔ i (ne_of_mem_erase hi)).le
          · linarith
      _ = a + b * Nx x := by
          have hterm : ∀ i ∈ univ.erase istar,
              Δ i + A * (Real.log c₀ + 4 * (Nx x - Nbar) / c₀) / Δ i =
                Δ i + A * (Real.log c₀ - 4 * Nbar / c₀) / Δ i + 4 * A / (c₀ * Δ i) * Nx x :=
            fun i hi => by
              have := (hΔ i (ne_of_mem_erase hi)).ne'
              field_simp
              ring
          rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, ha, hb]
          ring
  calc ∫ x, ∑ i, Δ i * (pullCount i (detRun f x n) : ℝ) ∂UCB.stackLaw ν
      ≤ ∫ x, (a + b * Nx x) ∂UCB.stackLaw ν :=
        integral_mono (integrable_finsetSum _ fun i _ =>
          (integrable_pullCount_detRun ν (measurable_of_kernel hπ) i n).const_mul _)
          ((integrable_const _).add (hNint.const_mul _)) hpath
    _ = a + b * ∫ x, Nx x ∂UCB.stackLaw ν := by
        rw [integral_add (integrable_const _) (hNint.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul]
    _ ≤ a + b * Nbar := by gcongr
    _ = 2 * K * D / (α - 2) + ∑ i ∈ univ.erase istar, (Δ i + A * Real.log c₀ / Δ i) := by
        have hterm : ∀ i ∈ univ.erase istar,
            Δ i + A * (Real.log c₀ - 4 * Nbar / c₀) / Δ i + 4 * A / (c₀ * Δ i) * Nbar =
              Δ i + A * Real.log c₀ / Δ i := fun i hi => by
          have := (hΔ i (ne_of_mem_erase hi)).ne'
          field_simp
          ring
        have e1 : a + b * Nbar = D * Nbar + ∑ i ∈ univ.erase istar,
            (Δ i + A * (Real.log c₀ - 4 * Nbar / c₀) / Δ i + 4 * A / (c₀ * Δ i) * Nbar) := by
          rw [ha, hb]
          simp only [sum_add_distrib]
          rw [← sum_mul]
          ring
        rw [e1, sum_congr rfl hterm, hNbar]
        ring

/-- **Structured UCB has logarithmic regret for every tie rule.** Let $K \ge 1$ arms have means
$\mu_i(\theta)$ that depend on a parameter $\theta$ in a set $\Theta$, let $\theta^* \in \Theta$ be
the true parameter, and let the rewards of arm $i$ have the law $P_i$, with
$\int e^{\lambda (x - \mu_i(\theta^*))} \, dP_i(x) \le e^{\lambda^2 \sigma^2 / 2}$ for every real
$\lambda$, where $\sigma > 0$. Let $\alpha > 2$. After $t$ rounds, let $T_j$ be the number of plays
of arm $j$ and $S_j$ the sum of their rewards; the plausible parameters are the $\theta \in \Theta$
with
$$\Bigl|\mu_j(\theta) - \frac{S_j}{T_j}\Bigr| < \sqrt{\frac{2 \alpha \sigma^2 \log (t + 1)}{T_j}}$$
for every arm $j$ with $T_j \ge 1$. A deterministic policy is optimistic if in every round $t + 1$
it plays an arm $a$ such that, for every arm $j$, every plausible $\theta$ and every
$c < \mu_j(\theta)$, some plausible $\theta'$ has $\mu_a(\theta') > c$: the supremum of $\mu_a$ over
the plausible parameters is the largest, and any arm may be played when no parameter is plausible.
Let $\Delta_i = \max_j \mu_j(\theta^*) - \mu_i(\theta^*)$ and $\Delta_{\max} = \max_i \Delta_i$.
Then the regret $R_n$ of an optimistic policy after $n$ rounds satisfies
$$R_n \le \sum_{i : \Delta_i > 0} \Bigl(\frac{8 \alpha \sigma^2 \log n}{\Delta_i} + \Delta_i\Bigr)
  + \frac{2 K \Delta_{\max}}{\alpha - 2}.$$

Source: Theorem 2 of [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured
bandits*, Advances in Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read:
Algorithm 1 and Theorem 2, p. 3, and the proof of Theorem 2 with Lemma 5, p. 5), whose argument is
used. Its algorithm prints the radius $\sqrt{\alpha \sigma^2 \log t / T_i(t - 1)}$, while its proofs
use $\sqrt{2 \alpha \sigma^2 \log t / T_i(t - 1)}$, which is used here. Derived here: the last term
$2 K \Delta_{\max} / (\alpha - 2)$ instead of $2 K \Delta_{\max} (\alpha - 1) / (\alpha - 2)$, as an
arm has at most $t - 1$ plays before round $t$. -/
theorem structuredUCB_regret_le {K : ℕ} [NeZero K] {Θ : Type*} (μ : Fin K → Θ → ℝ) (θs : Θ)
    (ν : StochasticBandit K) {σ2 : ℝ≥0} (hσ : 0 < σ2)
    (hν : ∀ i, HasSubgaussianMGF (fun x => x - μ i θs) σ2 (ν.law i)) {α : ℝ} (hα : 2 < α)
    (π : Policy K) (f : ∀ t, History K t → Fin K)
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) :
    let P : (t : ℕ) → History K t → Set Θ := fun t h => {θ | ∀ j, pullCount j h ≠ 0 →
      |(pullCount j h : ℝ) * μ j θ - ∑ s, (if (h s).1 = j then (h s).2 else 0)| <
        √(2 * α * σ2 * pullCount j h * Real.log (t + 1))}
    let Δ : Fin K → ℝ := fun i => univ.sup' univ_nonempty (fun j => μ j θs) - μ i θs
    (∀ t h j, ∀ θ ∈ P t h, ∀ c < μ j θ, ∃ θ' ∈ P t h, c < μ (f t h) θ') →
    ∀ n, regret ν π n ≤ ∑ i ∈ univ.filter (fun i => 0 < Δ i),
      (8 * α * σ2 * Real.log n / Δ i + Δ i) + 2 * K * univ.sup' univ_nonempty Δ / (α - 2) := by
  intro P Δ harg n
  obtain ⟨hmean, hν', hfin⟩ := setting μ θs ν hν
  have harg' : ∀ t (h : History K t) j, ∀ θ ∈ plaus μ α σ2 t h, ∀ c < μ j θ,
      ∃ θ' ∈ plaus μ α σ2 t h, c < μ (f t h) θ' := harg
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hΔdef : ∀ i, Δ i = univ.sup' univ_nonempty (fun j => μ j θs) - μ i θs := fun i => rfl
  have hmax : ν.maxMean = univ.sup' univ_nonempty (fun j => μ j θs) := by
    simp only [StochasticBandit.maxMean, hmean]
  obtain ⟨jstar, -, hjstar⟩ := exists_mem_eq_sup' univ_nonempty (fun j => μ j θs)
  have hgap : ∀ i, ν.maxMean - ν.mean i = Δ i := fun i => by rw [hmax, hmean, hΔdef]
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => by
    rw [hΔdef]
    exact sub_nonneg.2 (le_sup' (fun j => μ j θs) (mem_univ i))
  rw [regret_eq_integral ν hfin π hπ n]
  simp_rw [hgap]
  set Nx : (ℕ → Fin K → ℝ) → ℝ := fun x => ∑ t ∈ range n, ∑ j, ∑ s ∈ (Icc 1 t : Finset ℕ),
    {y : ℕ → Fin K → ℝ | √(2 * α * σ2 * (s : ℕ) * Real.log (t + 1)) ≤
      |∑ k ∈ range s, y k j - (s : ℕ) * μ j θs|}.indicator (1 : (ℕ → Fin K → ℝ) → ℝ) x
    with hNx
  obtain ⟨hNint, hNle⟩ := integral_bad_le ν hν' hσ hα (fun j => μ j θs)
    (fun j => (hmean j).symm) n
  set B := ∑ i ∈ univ.filter (fun i => 0 < Δ i), (8 * α * σ2 * Real.log n / Δ i + Δ i)
    with hB
  set D := univ.sup' univ_nonempty Δ with hDdef
  have hD0 : 0 ≤ D := (hΔ0 0).trans (le_sup' Δ (mem_univ 0))
  have hpath : ∀ x, ∑ i, Δ i * (pullCount i (detRun f x n) : ℝ) ≤ B + D * Nx x := by
    intro x
    classical
    refine pathwise_log f x n Δ hΔ0 (fun t => θs ∈ plaus μ α σ2 t (detRun f x t))
      (by positivity) ?_ (card_bad_le f x n)
    intro t _ hG i hi hfi
    have hij : μ i θs ≤ μ jstar θs := by
      rw [← hjstar]
      exact le_sup' (fun j => μ j θs) (mem_univ i)
    have h := mul_sq_le_of_optimistic hα0 hG (i := i) (j := jstar)
      (fun θ hθ c hc => by rw [← hfi]; exact harg' t _ jstar θ hθ c hc) hij
    have e : μ jstar θs - μ i θs = Δ i := by rw [hΔdef, ← hjstar]
    rwa [e] at h
  calc ∫ x, ∑ i, Δ i * (pullCount i (detRun f x n) : ℝ) ∂UCB.stackLaw ν
      ≤ ∫ x, (B + D * Nx x) ∂UCB.stackLaw ν :=
        integral_mono (integrable_finsetSum _ fun i _ =>
          (integrable_pullCount_detRun ν (measurable_of_kernel hπ) i n).const_mul _)
          ((integrable_const _).add (hNint.const_mul _)) hpath
    _ = B + D * ∫ x, Nx x ∂UCB.stackLaw ν := by
        rw [integral_add (integrable_const _) (hNint.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul]
    _ ≤ B + D * (2 * K / (α - 2)) := by gcongr
    _ = B + 2 * K * D / (α - 2) := by ring

/-- **Structured UCB has bounded regret when the samples of the best arm reveal it, for a tie rule
that favours that arm.** Let $K \ge 1$ arms have means $\mu_i(\theta)$ that depend on a parameter
$\theta$ in a set $\Theta$, let $\theta^* \in \Theta$ be the true parameter, let the rewards of arm
$i$ have the law $P_i$, with $\int e^{\lambda (x - \mu_i(\theta^*))} \, dP_i(x) \le e^{\lambda^2
\sigma^2 / 2}$ for every real $\lambda$, where $\sigma > 0$, and let $\alpha > 2$. Plausible
parameters and optimistic policies are defined as follows. After $t$ rounds, with $T_j$ plays of arm
$j$ and the sum $S_j$ of their rewards, $\theta$ is plausible if
$|\mu_j(\theta) - S_j / T_j| < \sqrt{2 \alpha \sigma^2 \log (t + 1) / T_j}$ for every arm $j$ with
$T_j \ge 1$, and an optimistic policy plays an arm whose supremum of the mean over the plausible
parameters is the largest. Let $i^\star$ be an arm and $\varepsilon > 0$ such that every
$\theta \in \Theta$ with $|\mu_{i^\star}(\theta) - \mu_{i^\star}(\theta^*)| < \varepsilon$ has
$\mu_i(\theta) < \mu_{i^\star}(\theta)$ for every $i \ne i^\star$. Let
$\Delta_i = \mu_{i^\star}(\theta^*) - \mu_i(\theta^*)$, $\Delta_{\max} = \max_i \Delta_i$, and for
$e > 0$
$$F(e) = \sum_{i \ne i^\star} \frac{16 \alpha \sigma^2}{\Delta_i^2}
  + \frac{8 \alpha \sigma^2}{e^2}, \qquad
  c(e) = 2K + 2 + \frac{8K}{\alpha - 2} + 2 F(e) \log (2 F(e)),$$
$$C(e) = \frac{2 K \Delta_{\max}}{\alpha - 2}
  + \sum_{i \ne i^\star} \Bigl(\Delta_i + \frac{8 \alpha \sigma^2 \log c(e)}{\Delta_i}\Bigr).$$
Let $R_n$ be the regret of an optimistic policy after $n$ rounds.

1. If, in every round where some parameter is plausible and some arm $j$ is strictly best in every
   plausible parameter and has more plays than every other arm, the policy plays $j$, then
   $R_n \le C(\varepsilon)$ for every $n$.
2. If moreover $\mu_i(\theta) + \eta \le \mu_{i^\star}(\theta)$ for every such $\theta$ and every
   $i \ne i^\star$, for some $\eta > 0$, then $R_n \le C(\min(\varepsilon, \eta))$ for every $n$,
   for every optimistic policy.

The hypothesis of item 1 holds for the rule that plays an arm strictly best in every plausible
parameter when there is one, and for the rule that plays an optimistic arm with the most plays. It
is needed: with the condition on $\Theta$ for every $\varepsilon$, an optimistic policy that breaks
ties toward a worse arm can have regret that grows like $\log n$.

Source: Theorem 3 of [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured
bandits*, Advances in Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read:
Theorem 3, p. 3, and Lemma 7 and the proof of Theorem 3, p. 6), stated there for $\alpha = 4$ and
every optimistic policy, whose argument is used: in a round where the true parameter is plausible
and $T_{i^\star} > 8 \alpha \sigma^2 \log (t + 1) / \varepsilon^2$, every plausible parameter makes
$i^\star$ strictly best. Lemma 7 concludes from this that $i^\star$ is played, but the suprema of
the means over the plausible parameters can be equal. Derived here: the hypothesis on the tie rule,
the uniform margin of item 2, every $\alpha > 2$, and the constant. -/
theorem structuredUCB_regret_bounded {K : ℕ} [NeZero K] {Θ : Type*} (μ : Fin K → Θ → ℝ)
    (θs : Θ) (ν : StochasticBandit K) {σ2 : ℝ≥0} (hσ : 0 < σ2)
    (hν : ∀ i, HasSubgaussianMGF (fun x => x - μ i θs) σ2 (ν.law i)) {α : ℝ} (hα : 2 < α)
    (π : Policy K) (f : ∀ t, History K t → Fin K)
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (istar : Fin K) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ θ, |μ istar θ - μ istar θs| < ε → ∀ i ≠ istar, μ i θ < μ istar θ) :
    let P : (t : ℕ) → History K t → Set Θ := fun t h => {θ | ∀ j, pullCount j h ≠ 0 →
      |(pullCount j h : ℝ) * μ j θ - ∑ s, (if (h s).1 = j then (h s).2 else 0)| <
        √(2 * α * σ2 * pullCount j h * Real.log (t + 1))}
    let Δ : Fin K → ℝ := fun i => μ istar θs - μ i θs
    let C : ℝ → ℝ := fun e => 2 * K * univ.sup' univ_nonempty Δ / (α - 2) +
      ∑ i ∈ univ.erase istar, (Δ i + 8 * α * σ2 * Real.log (2 * K + 2 + 8 * K / (α - 2) +
        2 * (∑ j ∈ univ.erase istar, 16 * α * σ2 / Δ j ^ 2 + 8 * α * σ2 / e ^ 2) *
          Real.log (2 * (∑ j ∈ univ.erase istar, 16 * α * σ2 / Δ j ^ 2 + 8 * α * σ2 / e ^ 2)))
            / Δ i)
    (∀ t h j, ∀ θ ∈ P t h, ∀ c < μ j θ, ∃ θ' ∈ P t h, c < μ (f t h) θ') →
    ((∀ t h j, (P t h).Nonempty → (∀ θ ∈ P t h, ∀ i ≠ j, μ i θ < μ j θ) →
        (∀ i ≠ j, pullCount i h < pullCount j h) → f t h = j) →
      ∀ n, regret ν π n ≤ C ε) ∧
    (∀ η, 0 < η → (∀ θ, |μ istar θ - μ istar θs| < ε → ∀ i ≠ istar, μ i θ + η ≤ μ istar θ) →
      ∀ n, regret ν π n ≤ C (min ε η)) := by
  intro P Δ C harg
  have harg' : ∀ t (h : History K t) j, ∀ θ ∈ plaus μ α σ2 t h, ∀ c < μ j θ,
      ∃ θ' ∈ plaus μ α σ2 t h, c < μ (f t h) θ' := harg
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hσ' : (0 : ℝ) < σ2 := by exact_mod_cast hσ
  have hbest : ∀ i ≠ istar, μ i θs < μ istar θs := hsep θs (by simpa using hε)
  refine ⟨fun htie n => ?_, fun η hη hmargin n => ?_⟩
  · have hE : 0 < 8 * α * σ2 / ε ^ 2 := by positivity
    refine regret_le_of_play μ θs ν hσ hν hα π f hπ istar hbest harg' hE
      (fun t h hs hT hT' => ?_) n
    have htie' : ∀ j, (plaus μ α σ2 t h).Nonempty →
        (∀ θ ∈ plaus μ α σ2 t h, ∀ i ≠ j, μ i θ < μ j θ) →
        (∀ i ≠ j, pullCount i h < pullCount j h) → f t h = j := htie t h
    obtain ⟨ρ, hρ, hnear⟩ := exists_lt_abs_sub_lt hα0 hs (i := istar) hε hT
    exact htie' istar ⟨θs, hs⟩ (fun θ hθ => hsep θ ((hnear θ hθ).trans hρ)) hT'
  · have hm : 0 < min ε η := lt_min hε hη
    have hE : 0 < 8 * α * σ2 / min ε η ^ 2 := by positivity
    refine regret_le_of_play μ θs ν hσ hν hα π f hπ istar hbest harg' hE
      (fun t h hs hT _ => ?_) n
    obtain ⟨ρ, hρ, hnear⟩ := exists_lt_abs_sub_lt hα0 hs (i := istar) hm hT
    by_contra hne
    have hρη : ρ < η := hρ.trans_le (min_le_right _ _)
    obtain ⟨θ', hθ', hc⟩ := harg' t h istar θs hs (μ istar θs + ρ - η) (by linarith)
    have h1 := abs_lt.1 (hnear θ' hθ')
    have h2 := hmargin θ' ((hnear θ' hθ').trans (hρ.trans_le (min_le_left _ _))) _ hne
    linarith

end Cslib.MachineLearning.Bandit
