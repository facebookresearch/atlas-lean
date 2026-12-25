/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Gaussian.Real
import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
import CSLibExt.MachineLearning.UCB.RegretBound
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A structured bandit with `log log n` regret in a class of policies: two policies

The bandit of `CSLibExt.MachineLearning.Bandit.StructuredLogLogRegret`: two arms with Gaussian
rewards of variance `1`, with means `0` and `-1` under the reference parameter `θ₀`, and
`εᵢ = 1 / √nᵢ` and `bᵢ = √(2ⁱ / i)` under the parameter `θᵢ`, `i ≥ 1`, where `nᵢ = 2 ^ 2 ^ i`.
In round `r`, `Tₐ` is the number of earlier plays of arm `a` and `Sₐ` the sum of their rewards.

* `structuredLogLog_regret_le`: the policy that plays arm `1` if `T₁ < 4 log r / b_{J(r)}²`,
  where `J(r)` is the least `j ≥ 1` with `r ≤ n_{j+1}`, or if `S₁ ≥ 0`, or if `T₀ ≥ 1` and
  `S₀ ≥ √(6 T₀ log r)`, and arm `0` otherwise, has regret at most `8 log log n + 8` under `θ₀`;
  under `θᵢ` it plays arm `0` at most `2` times in expectation in the first `n_{i+1}` rounds,
  and at most `24 nᵢ log n + 2` times in the first `n` rounds.
* `structuredLogLog_consistent_regret_le`: the policy that plays arm `1` if `T₀ ≥ 1` and
  `S₀ ≥ √(6 T₀ log r)`, and arm `0` otherwise, has regret at most `1` under `θ₀`, and under `θᵢ`
  it plays arm `0` at most `24 nᵢ log n + 2` times in expectation in the first `n` rounds.

The first policy plays arm `0` at most `2 ≤ √nᵢ` times in expectation in the first `nᵢ` rounds
under every `θᵢ`: it is in the class of policies with `Eᵢ[T₀(nᵢ)] ≤ C √nᵢ` for every `i`, in
which the regret under `θ₀` is at least `log log nᵢ / 4 - 2 log (2 √e (1 + C))` at the horizon
`nᵢ`. Within that class the least regret under `θ₀` thus grows like `log log n`, strictly between
bounded and logarithmic. The class is needed: the second policy has logarithmic regret under every
`θᵢ` and bounded regret under `θ₀`.

## Proof outline

Both policies are deterministic, so their runs read the rewards of each arm from a fixed sequence of
independent draws, in order. Under `θ₀`, the plays of arm `1` of the first policy are of three
kinds: forced plays, at most `max_{r ≤ n} 4 log r / b_{J(r)}² + 1 ≤ 8 log 2 · J(n) + 1`, since
`log r ≤ 2^{J(r)+1} log 2`; plays with `S₁ ≥ 0`, one for each number `s` of earlier plays of
arm `1` whose `s` first rewards have a nonnegative sum, of chance at most `exp (-s / 2)`; plays
with a large `S₀`, of chance at most `r⁻³` for each value of `T₀`. With `2^{J(n)} log 2 ≤ log n`
this gives `8 log log n + 8`. Under `θᵢ`, before round `n_{i+1}` the forced plays give at least
`4 log r / bᵢ²` plays of arm `1` before each play of arm `0`, whose rewards then have a negative sum
with chance at most `2 / r²`. A play of arm `0` after `m ≥ 24 nᵢ log n` earlier plays of arm `0`
needs `S₀ < √(6 m log r) ≤ m εᵢ / 2`, of chance at most `r⁻³`.

## References

* [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
  Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read: Sections 6 and 8
  and Appendix A).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

/-! ### Counting on the run of a deterministic policy -/

section Count

variable (f : ∀ t, History 2 t → Fin 2) (x : ℕ → Fin 2 → ℝ)

-- The number of plays of an arm is the number of earlier rounds that chose it.
private theorem pullCount_detRun_eq_card (i : Fin 2) (n : ℕ) :
    pullCount i (detRun f x n) = ((range n).filter fun t => f t (detRun f x t) = i).card := by
  induction n with
  | zero => simp [pullCount]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

private theorem pullCount_detRun_mono (i : Fin 2) {t t' : ℕ} (h : t ≤ t') :
    pullCount i (detRun f x t) ≤ pullCount i (detRun f x t') := by
  rw [pullCount_detRun_eq_card, pullCount_detRun_eq_card]
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

private theorem pullCount_detRun_succ_of_eq {i : Fin 2} {t : ℕ} (h : f t (detRun f x t) = i) :
    pullCount i (detRun f x (t + 1)) = pullCount i (detRun f x t) + 1 := by
  rw [detRun_succ, pullCount_snoc]
  simp [h]

-- Rounds that play an arm, each with an earlier number of plays of that arm in `V`, are at most
-- as many as the elements of `V`.
private theorem card_le_of_pullCount_mem {i : Fin 2} (S V : Finset ℕ)
    (hS : ∀ t ∈ S, f t (detRun f x t) = i ∧ pullCount i (detRun f x t) ∈ V) : S.card ≤ V.card := by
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

-- The rounds that play an arm with fewer than `G` earlier plays of it are at most `G + 1`.
private theorem card_lt_le {i : Fin 2} (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    (((range n).filter fun t =>
      f t (detRun f x t) = i ∧ (pullCount i (detRun f x t) : ℝ) < G).card : ℝ) ≤ G + 1 := by
  have h := card_le_of_pullCount_mem f x (i := i) ((range n).filter fun t =>
      f t (detRun f x t) = i ∧ (pullCount i (detRun f x t) : ℝ) < G) (range ⌈G⌉₊) fun t ht => by
    have h' := mem_filter.1 ht
    exact ⟨h'.2.1, mem_range.2 (Nat.cast_lt.1 (h'.2.2.trans_le (Nat.le_ceil G)))⟩
  rw [card_range] at h
  calc _ ≤ (⌈G⌉₊ : ℝ) := by exact_mod_cast h
    _ ≤ G + 1 := (Nat.ceil_lt_add_one hG).le

-- The indicator of a set at a point, as a real number.
private theorem indicator_one_eq {α : Type*} (E : Set α) (y : α) [Decidable (y ∈ E)] :
    E.indicator (1 : α → ℝ) y = if y ∈ E then 1 else 0 := by
  simp only [Set.indicator_apply, Pi.one_apply]

-- The rounds that play arm `1` with a nonnegative sum of its rewards: one for each number of
-- earlier plays whose sum of stack entries is nonnegative.
private theorem card_sum_nonneg_le (n : ℕ) :
    (((range n).filter fun t =>
      f t (detRun f x t) = 1 ∧ 0 ≤ UCB.rewardSum 1 (detRun f x t)).card : ℝ) ≤
      ∑ s ∈ range n, {y : ℕ → Fin 2 → ℝ | 0 ≤ ∑ k ∈ range s, y k 1}.indicator 1 x := by
  classical
  have h := card_le_of_pullCount_mem f x (i := 1) ((range n).filter fun t =>
      f t (detRun f x t) = 1 ∧ 0 ≤ UCB.rewardSum 1 (detRun f x t))
    ((range n).filter fun s => 0 ≤ ∑ k ∈ range s, x k 1) fun t ht => by
      have h' := mem_filter.1 ht
      refine ⟨h'.2.1, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩⟩
      · exact (pullCount_le 1 _).trans_lt (mem_range.1 h'.1)
      · have h2 := h'.2.2
        rwa [UCB.rewardSum_detRun] at h2
  refine (Nat.cast_le.2 h).trans (le_of_eq ?_)
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [indicator_one_eq]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp

-- The rounds at which the sum of the rewards of arm `0` is large: each is counted by its number of
-- earlier plays of arm `0`.
private theorem card_cond_le (n : ℕ) :
    (((range n).filter fun t => 1 ≤ pullCount 0 (detRun f x t) ∧
      √(6 * pullCount 0 (detRun f x t) * Real.log (t + 1)) ≤
        UCB.rewardSum 0 (detRun f x t)).card : ℝ) ≤
      ∑ t ∈ range n, ∑ m ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin 2 → ℝ |
        √(6 * (m : ℕ) * Real.log (t + 1)) ≤ ∑ k ∈ range m, y k 0}.indicator 1 x := by
  classical
  rw [card_eq_sum_ones, Nat.cast_sum]
  calc ∑ t ∈ (range n).filter (fun t => 1 ≤ pullCount 0 (detRun f x t) ∧
        √(6 * pullCount 0 (detRun f x t) * Real.log (t + 1)) ≤
          UCB.rewardSum 0 (detRun f x t)), ((1 : ℕ) : ℝ)
      ≤ ∑ t ∈ (range n).filter (fun t => 1 ≤ pullCount 0 (detRun f x t) ∧
        √(6 * pullCount 0 (detRun f x t) * Real.log (t + 1)) ≤
          UCB.rewardSum 0 (detRun f x t)), ∑ m ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin 2 → ℝ |
            √(6 * (m : ℕ) * Real.log (t + 1)) ≤ ∑ k ∈ range m, y k 0}.indicator 1 x := by
        refine sum_le_sum fun t ht => ?_
        have h' := mem_filter.1 ht
        have h1 := h'.2.1
        have h2 := h'.2.2
        rw [UCB.rewardSum_detRun] at h2
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => {y : ℕ → Fin 2 → ℝ |
          √(6 * (m : ℕ) * Real.log (t + 1)) ≤ ∑ k ∈ range m, y k 0}.indicator
            (1 : (ℕ → Fin 2 → ℝ) → ℝ) x)
          (fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (mem_Icc.2 ⟨h1, pullCount_le 0 _⟩))
        rw [Set.indicator_of_mem (show x ∈ {y : ℕ → Fin 2 → ℝ | √(6 *
          (pullCount 0 (detRun f x t) : ℕ) * Real.log (t + 1)) ≤
            ∑ k ∈ range (pullCount 0 (detRun f x t)), y k 0} from h2)]
        simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
        sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

-- The rounds that play arm `0` after at least `L t` plays of arm `1` with a negative sum of its
-- rewards: each is counted by its number of earlier plays of arm `1`.
private theorem card_arm0_le (n : ℕ) (L : ℕ → ℝ)
    (hf : ∀ t < n, f t (detRun f x t) = 0 →
      L t ≤ pullCount 1 (detRun f x t) ∧ UCB.rewardSum 1 (detRun f x t) < 0) :
    (pullCount 0 (detRun f x n) : ℝ) ≤
      ∑ t ∈ range n, ∑ s ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin 2 → ℝ |
        L t ≤ (s : ℕ) ∧ ∑ k ∈ range s, y k 1 < 0}.indicator 1 x := by
  classical
  rw [pullCount_detRun_eq_card, card_eq_sum_ones, Nat.cast_sum]
  calc ∑ t ∈ (range n).filter (fun t => f t (detRun f x t) = 0), ((1 : ℕ) : ℝ)
      ≤ ∑ t ∈ (range n).filter (fun t => f t (detRun f x t) = 0), ∑ s ∈ (Icc 1 t : Finset ℕ),
          {y : ℕ → Fin 2 → ℝ | L t ≤ (s : ℕ) ∧ ∑ k ∈ range s, y k 1 < 0}.indicator 1 x := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨htn, h0⟩ := mem_filter.1 ht
        obtain ⟨h1, h2⟩ := hf t (mem_range.1 htn) h0
        rw [UCB.rewardSum_detRun] at h2
        have hs1 : 1 ≤ pullCount 1 (detRun f x t) := by
          by_contra h
          rw [show pullCount 1 (detRun f x t) = 0 by omega] at h2
          simp at h2
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun s => {y : ℕ → Fin 2 → ℝ |
          L t ≤ (s : ℕ) ∧ ∑ k ∈ range s, y k 1 < 0}.indicator (1 : (ℕ → Fin 2 → ℝ) → ℝ) x)
          (fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (mem_Icc.2 ⟨hs1, pullCount_le 1 _⟩))
        rw [Set.indicator_of_mem (show x ∈ {y : ℕ → Fin 2 → ℝ |
          L t ≤ (pullCount 1 (detRun f x t) : ℕ) ∧
            ∑ k ∈ range (pullCount 1 (detRun f x t)), y k 1 < 0} from ⟨h1, h2⟩)]
        simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
        sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

-- The rounds that play arm `0` when the sum of its rewards is below its threshold: those with
-- fewer than `M` earlier plays of arm `0`, and the others, each counted by its number of earlier
-- plays of arm `0`.
private theorem card_arm0_le' (n : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ t < n, f t (detRun f x t) = 0 → ¬ (1 ≤ pullCount 0 (detRun f x t) ∧
      √(6 * pullCount 0 (detRun f x t) * Real.log (t + 1)) ≤ UCB.rewardSum 0 (detRun f x t))) :
    (pullCount 0 (detRun f x n) : ℝ) ≤ M + 1 +
      ∑ t ∈ range n, ∑ m ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin 2 → ℝ |
        M ≤ (m : ℕ) ∧ ∑ k ∈ range m, y k 0 < √(6 * (m : ℕ) * Real.log (t + 1))}.indicator 1 x := by
  classical
  set S := (range n).filter fun t => f t (detRun f x t) = 0
  have hsplit : (S.card : ℝ) ≤
      ((S.filter fun t => (pullCount 0 (detRun f x t) : ℝ) < M).card : ℝ) +
        ((S.filter fun t => ¬ (pullCount 0 (detRun f x t) : ℝ) < M).card : ℝ) := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not]
  have h1 : ((S.filter fun t => (pullCount 0 (detRun f x t) : ℝ) < M).card : ℝ) ≤ M + 1 := by
    refine le_trans (le_of_eq ?_) (card_lt_le f x (i := 0) n (by linarith))
    congr 2
    ext t
    simp [S, and_assoc]
  have h2 : ((S.filter fun t => ¬ (pullCount 0 (detRun f x t) : ℝ) < M).card : ℝ) ≤
      ∑ t ∈ range n, ∑ m ∈ (Icc 1 t : Finset ℕ), {y : ℕ → Fin 2 → ℝ |
        M ≤ (m : ℕ) ∧ ∑ k ∈ range m, y k 0 < √(6 * (m : ℕ) * Real.log (t + 1))}.indicator 1 x := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (filter_subset _ _)) fun t _ _ =>
        sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    obtain ⟨ht', hM'⟩ := mem_filter.1 ht
    obtain ⟨htn, h0⟩ := mem_filter.1 ht'
    push Not at hM'
    have hm1 : 1 ≤ pullCount 0 (detRun f x t) := by exact_mod_cast hM.trans hM'
    have hlt := hf t (mem_range.1 htn) h0
    rw [not_and, not_le, UCB.rewardSum_detRun] at hlt
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => {y : ℕ → Fin 2 → ℝ |
      M ≤ (m : ℕ) ∧ ∑ k ∈ range m, y k 0 < √(6 * (m : ℕ) * Real.log (t + 1))}.indicator
        (1 : (ℕ → Fin 2 → ℝ) → ℝ) x)
      (fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (mem_Icc.2 ⟨hm1, pullCount_le 0 _⟩))
    rw [Set.indicator_of_mem (show x ∈ {y : ℕ → Fin 2 → ℝ | M ≤ (pullCount 0 (detRun f x t) : ℕ) ∧
      ∑ k ∈ range (pullCount 0 (detRun f x t)), y k 0 <
        √(6 * (pullCount 0 (detRun f x t) : ℕ) * Real.log (t + 1))} from ⟨hM', hlt hm1⟩)]
    simp
  rw [pullCount_detRun_eq_card]
  linarith

end Count

/-! ### Numbers -/

-- `∑_{t < n} 1 / ((t + 1)(t + 2)) = 1 - 1 / (n + 1)`.
private theorem sum_inv_mul_eq (n : ℕ) :
    ∑ t ∈ range n, 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    field_simp
    ring

private theorem sum_inv_mul_le (n : ℕ) :
    ∑ t ∈ range n, 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 1 := by
  rw [sum_inv_mul_eq]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

-- `∑_{t < n} ∑_{1 ≤ m ≤ t} (t + 1)⁻³ ≤ 1`.
private theorem sum_sum_inv_cube_le (n : ℕ) :
    ∑ t ∈ range n, ∑ _m ∈ (Icc 1 t : Finset ℕ), 1 / ((t : ℝ) + 1) ^ 3 ≤ 1 := by
  refine le_trans (sum_le_sum fun t _ => ?_) (sum_inv_mul_le n)
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

-- `∑_{s < n} exp (-s / 2) ≤ 3`.
private theorem sum_exp_neg_half_le (n : ℕ) : ∑ s ∈ range n, Real.exp (-(s : ℝ) / 2) ≤ 3 := by
  have hq : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have e : ∀ s : ℕ, Real.exp (-(s : ℝ) / 2) = Real.exp (-1 / 2) ^ s := fun s => by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [e]
  rw [range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le (by linarith)).trans ?_
  rw [pow_zero, div_le_iff₀ (by linarith)]
  linarith

-- `exp (-(k log r)) = 1 / r ^ k`.
private theorem exp_neg_mul_log (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.exp (-(k * Real.log r)) = 1 / r ^ k := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hr k), one_div]

-- A geometric tail: the sum of `exp (-s c)` over the `s ∈ [1, t]` with `s ≥ L`.
private theorem sum_ite_exp_le (t : ℕ) {L c : ℝ} (hc : 0 < c) :
    ∑ s ∈ (Icc 1 t : Finset ℕ), (if L ≤ s then Real.exp (-(s * c)) else 0) ≤
      Real.exp (-(L * c)) / (1 - Real.exp (-c)) := by
  classical
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have e : ∀ s : ℕ, Real.exp (-(s * c)) = Real.exp (-c) ^ s := fun s => by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico ⌈L⌉₊ (t + 1)) (fun s hs => ?_)
    fun s _ _ => (Real.exp_pos _).le).trans ?_
  · obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
    rw [mem_Icc] at hs1
    exact mem_Ico.2 ⟨Nat.ceil_le.2 hs2, by omega⟩
  simp_rw [e]
  refine (geom_sum_Ico_le_of_lt_one hq0 hq1).trans ?_
  rw [← e]
  gcongr
  exact Nat.le_ceil L

-- `∑_{t < n} ∑_{1 ≤ s ≤ t, s ≥ L_t} exp (-s c) ≤ 2` when `L_t c = 2 log (t + 1)` and `c ≥ 1`.
private theorem sum_sum_ite_exp_le (n : ℕ) (L : ℕ → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (hL : ∀ t : ℕ, L t * c = 2 * Real.log (t + 1)) :
    ∑ t ∈ range n, ∑ s ∈ (Icc 1 t : Finset ℕ), (if L t ≤ s then Real.exp (-(s * c)) else 0) ≤
      2 := by
  have hq : 1 / (1 - Real.exp (-c)) ≤ 2 := by
    have h1 : Real.exp (-c) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hterm : ∀ t : ℕ, ∑ s ∈ (Icc 1 t : Finset ℕ),
      (if L t ≤ s then Real.exp (-(s * c)) else 0) ≤ 2 / ((t : ℝ) + 1) ^ 2 := fun t => by
    refine (sum_ite_exp_le t (by linarith)).trans ?_
    rw [hL t, show -(2 * Real.log ((t : ℝ) + 1)) = -(((2 : ℕ) : ℝ) * Real.log ((t : ℝ) + 1)) by
      norm_num, exp_neg_mul_log 2 (by positivity), div_eq_mul_one_div _ (1 - _)]
    calc 1 / ((t : ℝ) + 1) ^ 2 * (1 / (1 - Real.exp (-c))) ≤ 1 / ((t : ℝ) + 1) ^ 2 * 2 := by
          gcongr
      _ = 2 / ((t : ℝ) + 1) ^ 2 := by ring
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h0 : ∑ s ∈ (Icc 1 0 : Finset ℕ), (if L 0 ≤ s then Real.exp (-(s * c)) else 0) = 0 := by
      simp
    rw [h0, add_zero]
    calc ∑ t ∈ range n, ∑ s ∈ (Icc 1 (t + 1) : Finset ℕ),
          (if L (t + 1) ≤ s then Real.exp (-(s * c)) else 0)
        ≤ ∑ t ∈ range n, 2 * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) := by
          refine sum_le_sum fun t _ => (hterm (t + 1)).trans ?_
          push_cast
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ 2 := by
          rw [← mul_sum]
          linarith [sum_inv_mul_le n]

-- `log (log 2) ≥ -3/8`.
private theorem log_log_two_ge : -(3 / 8 : ℝ) ≤ Real.log (Real.log 2) := by
  have h1 : 1 + 3 / 8 + (3 / 8 : ℝ) ^ 2 / 2 ≤ Real.exp (3 / 8) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h2 : Real.exp (-(3 / 8)) ≤ Real.log 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (Real.log_pos (by norm_num))]
    have := Real.log_two_gt_d9
    rw [inv_le_iff_one_le_mul₀ (Real.log_pos (by norm_num))]
    nlinarith
  calc -(3 / 8 : ℝ) = Real.log (Real.exp (-(3 / 8))) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.log 2) := Real.log_le_log (Real.exp_pos _) h2

/-! ### The epochs and the forcing level -/

-- The epoch of round `r`: the least `j ≥ 1` with `r ≤ 2 ^ 2 ^ (j + 1)`.
private def epoch (r : ℕ) : ℕ := max 1 (Nat.findGreatest (fun j => 2 ^ 2 ^ j < r) r)

private theorem one_le_epoch (r : ℕ) : 1 ≤ epoch r := le_max_left _ _

private theorem le_two_pow_epoch (r : ℕ) : r ≤ 2 ^ 2 ^ (epoch r + 1) := by
  set j := Nat.findGreatest (fun j => 2 ^ 2 ^ j < r) r with hj
  have h1 : r ≤ 2 ^ 2 ^ (j + 1) := by
    by_cases hjr : j + 1 ≤ r
    · have := Nat.findGreatest_is_greatest (P := fun j => 2 ^ 2 ^ j < r) (lt_add_one j) hjr
      omega
    · have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (j + 1) < 2 ^ 2 ^ (j + 1) := Nat.lt_two_pow_self
      omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_))
  simp only [epoch, ← hj]
  omega

private theorem epoch_le {i r : ℕ} (hi : 1 ≤ i) (hr : r ≤ 2 ^ 2 ^ (i + 1)) : epoch r ≤ i := by
  unfold epoch
  refine max_le hi ?_
  set j := Nat.findGreatest (fun j => 2 ^ 2 ^ j < r) r with hj
  by_cases h0 : j = 0
  · omega
  have hP : 2 ^ 2 ^ j < r := Nat.findGreatest_of_ne_zero (P := fun j => 2 ^ 2 ^ j < r) hj.symm h0
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hP.trans_le hr)
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
  omega

private theorem epoch_mono {r r' : ℕ} (h : r ≤ r') : epoch r ≤ epoch r' :=
  epoch_le (one_le_epoch r') (h.trans (le_two_pow_epoch r'))

private theorem two_pow_epoch_mul_log_le {n : ℕ} (hn : 4 ≤ n) :
    2 ^ epoch n * Real.log 2 ≤ Real.log n := by
  unfold epoch
  set j := Nat.findGreatest (fun j => 2 ^ 2 ^ j < n) n with hj
  by_cases h0 : j ≤ 1
  · rw [show max 1 j = 1 by omega]
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 2 ≤ n by
      norm_num
      exact_mod_cast hn)
    rw [Real.log_pow] at h
    push_cast at h
    norm_num
    linarith
  · have hP : 2 ^ 2 ^ j < n :=
      Nat.findGreatest_of_ne_zero (P := fun j => 2 ^ 2 ^ j < n) hj.symm (by omega)
    rw [show max 1 j = j by omega]
    have h := Real.log_le_log (by positivity) (show ((2 ^ 2 ^ j : ℕ) : ℝ) ≤ n by
      exact_mod_cast hP.le)
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    exact h

private theorem sq_b (j : ℕ) : √(2 ^ j / (j : ℝ)) ^ 2 = 2 ^ j / j :=
  Real.sq_sqrt (by positivity)

private theorem b_sq_mono {j i : ℕ} (hj : 1 ≤ j) (h : j ≤ i) : (2 : ℝ) ^ j / j ≤ 2 ^ i / i := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hji ih =>
    refine ih.trans ?_
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hj.trans hji
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    rw [pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) i]

-- The forcing level of round `t + 1` is at most `8 log 2` times its epoch.
private theorem force_le (t : ℕ) :
    4 * Real.log ((t : ℝ) + 1) / √(2 ^ epoch (t + 1) / (epoch (t + 1) : ℝ)) ^ 2 ≤
      8 * epoch (t + 1) * Real.log 2 := by
  have hJ : (1 : ℝ) ≤ epoch (t + 1) := by exact_mod_cast one_le_epoch (t + 1)
  rw [sq_b, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := Real.log_le_log (by positivity) (show ((t + 1 : ℕ) : ℝ) ≤
    ((2 ^ 2 ^ (epoch (t + 1) + 1) : ℕ) : ℝ) by exact_mod_cast le_two_pow_epoch (t + 1))
  push_cast at h
  rw [Real.log_pow, pow_succ] at h
  push_cast at h
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 * epoch (t + 1) by positivity)
  nlinarith

-- Before the end of epoch `i`, the forcing level is at least `4 log (t + 1) / bᵢ²`.
private theorem force_ge {i t : ℕ} (hi : 1 ≤ i) (ht : t + 1 ≤ 2 ^ 2 ^ (i + 1)) :
    4 * Real.log ((t : ℝ) + 1) / √(2 ^ i / (i : ℝ)) ^ 2 ≤
      4 * Real.log ((t : ℝ) + 1) / √(2 ^ epoch (t + 1) / (epoch (t + 1) : ℝ)) ^ 2 := by
  rw [sq_b, sq_b]
  have hJ := one_le_epoch (t + 1)
  have hle := epoch_le hi ht
  have hlog : 0 ≤ 4 * Real.log ((t : ℝ) + 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]))
  exact div_le_div_of_nonneg_left hlog (by positivity) (b_sq_mono hJ hle)

/-! ### Gaussian tails on the stacks -/

-- A Gaussian law of variance `1`, centred, has a sub-Gaussian moment-generating function with
-- parameter `1`.
private theorem hasSubgaussianMGF_gaussianReal (m : ℝ) :
    HasSubgaussianMGF (fun x => x - m) 1 (gaussianReal m 1) := by
  rw [← HasSubgaussianMGF.id_map_iff (by fun_prop)]
  have e : (gaussianReal m 1).map (fun x => x - m) = gaussianReal 0 1 := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [e]
  exact ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
    fun t => by rw [mgf_id_gaussianReal]; simp⟩

-- The means of a bandit with Gaussian arms of variance `1`, and the sub-Gaussian bound.
private theorem gaussian_bandit (ν : StochasticBandit 2) {m₀ m₁ : ℝ}
    (hν : ν.law 0 = gaussianReal m₀ 1 ∧ ν.law 1 = gaussianReal m₁ 1) :
    (ν.mean 0 = m₀ ∧ ν.mean 1 = m₁) ∧
      ∀ j, HasSubgaussianMGF (fun r => r - ν.mean j) 1 (ν.law j) := by
  have h0 : ν.mean 0 = m₀ := by rw [StochasticBandit.mean, hν.1]; exact integral_id_gaussianReal
  have h1 : ν.mean 1 = m₁ := by rw [StochasticBandit.mean, hν.2]; exact integral_id_gaussianReal
  refine ⟨⟨h0, h1⟩, fun j => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [h0, hν.1]; exact hasSubgaussianMGF_gaussianReal m₀
  · rw [h1, hν.2]; exact hasSubgaussianMGF_gaussianReal m₁

-- Hoeffding on the stacks: upper tail of the sum of the first `s` centred entries of an arm.
private theorem stack_tail (ν : StochasticBandit 2)
    (hν : ∀ j, HasSubgaussianMGF (fun r => r - ν.mean j) 1 (ν.law j)) (j : Fin 2) (s : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (UCB.stackLaw ν).real {x | a ≤ ∑ k ∈ range s, (x k j - ν.mean j)} ≤
      Real.exp (-a ^ 2 / (2 * s)) := by
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_entry_sub ν j (ν.mean j)) (n := s)
    (fun m _ => UCB.hasSubgaussianMGF_entry_sub hν m j) ha
  simpa using h

-- Hoeffding on the stacks: lower tail of the sum of the first `s` entries of an arm.
private theorem stack_tail' (ν : StochasticBandit 2)
    (hν : ∀ j, HasSubgaussianMGF (fun r => r - ν.mean j) 1 (ν.law j)) (j : Fin 2) (s : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (UCB.stackLaw ν).real {x | a ≤ ∑ k ∈ range s, (ν.mean j - x k j)} ≤
      Real.exp (-a ^ 2 / (2 * s)) := by
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_sub_entry ν j (ν.mean j)) (n := s)
    (fun m _ => UCB.hasSubgaussianMGF_sub_entry hν m j) ha
  simpa using h

-- Under the reference parameter, the first `s` rewards of arm `1` have a nonnegative sum with
-- probability at most `exp (-s / 2)`.
private theorem prob_sum_one_nonneg (ν : StochasticBandit 2)
    (hν : ν.law 0 = gaussianReal 0 1 ∧ ν.law 1 = gaussianReal (-1) 1) (s : ℕ) :
    (UCB.stackLaw ν).real {x | 0 ≤ ∑ k ∈ range s, x k 1} ≤ Real.exp (-(s : ℝ) / 2) := by
  obtain ⟨⟨-, hm1⟩, hsub⟩ := gaussian_bandit ν hν
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine (measureReal_mono (fun x hx => ?_)).trans ((stack_tail ν hsub 1 s hsR.le).trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [UCB.sum_range_sub, hm1]
    linarith
  · congr 1
    field_simp

-- Under the reference parameter, the first `m ≥ 1` rewards of arm `0` sum to at least
-- `√(6 m log r)` with probability at most `r⁻³`.
private theorem prob_sum_zero_ge (ν : StochasticBandit 2)
    (hν : ν.law 0 = gaussianReal 0 1 ∧ ν.law 1 = gaussianReal (-1) 1) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 1 ≤ r) :
    (UCB.stackLaw ν).real {x | √(6 * m * Real.log r) ≤ ∑ k ∈ range m, x k 0} ≤ 1 / r ^ 3 := by
  obtain ⟨⟨hm0, -⟩, hsub⟩ := gaussian_bandit ν hν
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine (measureReal_mono (fun x hx => ?_)).trans
    ((stack_tail ν hsub 0 m (a := √(6 * m * Real.log r)) (Real.sqrt_nonneg _)).trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [UCB.sum_range_sub, hm0]
    simpa using hx
  · rw [Real.sq_sqrt (by positivity),
      show -(6 * m * Real.log r) / (2 * m) = -(((3 : ℕ) : ℝ) * Real.log r) by field_simp; ring,
      exp_neg_mul_log 3 (by linarith)]

-- Under the parameter with means `ε` and `b ≥ 0`, the first `s ≥ 1` rewards of arm `1` have a
-- negative sum with probability at most `exp (-s b² / 2)`.
private theorem prob_sum_one_neg (ν : StochasticBandit 2) {ε b : ℝ}
    (hν : ν.law 0 = gaussianReal ε 1 ∧ ν.law 1 = gaussianReal b 1) (hb : 0 ≤ b) (L : ℝ) {s : ℕ}
    (hs : 1 ≤ s) :
    (UCB.stackLaw ν).real {x | L ≤ s ∧ ∑ k ∈ range s, x k 1 < 0} ≤
      if L ≤ s then Real.exp (-(s * (b ^ 2 / 2))) else 0 := by
  obtain ⟨⟨-, hm1⟩, hsub⟩ := gaussian_bandit ν hν
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  split_ifs with hL
  · refine (measureReal_mono (fun x hx => ?_)).trans
      ((stack_tail' ν hsub 1 s (a := s * b) (by positivity)).trans_eq ?_)
    · obtain ⟨-, hx⟩ := hx
      change s * b ≤ ∑ k ∈ range s, (ν.mean 1 - x k 1)
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hm1]
      linarith
    · congr 1
      field_simp
  · have : {x : ℕ → Fin 2 → ℝ | L ≤ s ∧ ∑ k ∈ range s, x k 1 < 0} = ∅ := by
      ext x
      simp [hL]
    rw [this]
    simp

-- Under the parameter with means `ε > 0` and `b`, after `m ≥ M` plays with `M ε² ≥ 24 log r`,
-- the first `m` rewards of arm `0` sum to less than `√(6 m log r)` with probability at most
-- `r⁻³`.
private theorem prob_sum_zero_lt (ν : StochasticBandit 2) {ε b : ℝ}
    (hν : ν.law 0 = gaussianReal ε 1 ∧ ν.law 1 = gaussianReal b 1) (hε : 0 < ε) {M r : ℝ}
    (hr : 1 ≤ r) (hM : 24 * Real.log r ≤ M * ε ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    (UCB.stackLaw ν).real {x | M ≤ m ∧ ∑ k ∈ range m, x k 0 < √(6 * m * Real.log r)} ≤
      1 / r ^ 3 := by
  obtain ⟨⟨hm0, -⟩, hsub⟩ := gaussian_bandit ν hν
  by_cases hMm : M ≤ m
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
    have h24 : 24 * Real.log r ≤ m * ε ^ 2 :=
      hM.trans (mul_le_mul_of_nonneg_right hMm (sq_nonneg ε))
    have hsq : √(6 * m * Real.log r) ≤ m * ε / 2 := by
      rw [show m * ε / 2 = √((m * ε / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left h24 hmR.le
      nlinarith
    refine (measureReal_mono (fun x hx => ?_)).trans
      ((stack_tail' ν hsub 0 m (a := m * ε / 2) (by positivity)).trans ?_)
    · obtain ⟨-, hx⟩ := hx
      change m * ε / 2 ≤ ∑ k ∈ range m, (ν.mean 0 - x k 0)
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hm0]
      linarith
    · rw [show -(m * ε / 2) ^ 2 / (2 * m) = -(m * ε ^ 2 / 8) by field_simp; ring,
        ← exp_neg_mul_log 3 (by linarith)]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
  · have : {x : ℕ → Fin 2 → ℝ | M ≤ m ∧ ∑ k ∈ range m, x k 0 < √(6 * m * Real.log r)} = ∅ := by
      ext x
      simp [hMm]
    rw [this]
    simp only [measureReal_empty]
    positivity

/-! ### The two policies -/

-- The choice of the policy with forced plays of arm `1`, for the forcing levels `g`.
private noncomputable def starArm (g : ℕ → ℝ) (t : ℕ) (h : History 2 t) : Fin 2 :=
  if (pullCount 1 h : ℝ) < g t then 1
  else if 0 ≤ UCB.rewardSum 1 h then 1
  else if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h then 1
  else 0

-- The choice of the policy that plays arm `1` only when the sum of the rewards of arm `0` is
-- large.
private noncomputable def testArm (t : ℕ) (h : History 2 t) : Fin 2 :=
  if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h then 1
  else 0

private theorem measurableSet_cond (t : ℕ) : MeasurableSet {h : History 2 t |
    1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h} :=
  (measurableSet_le measurable_const (measurable_pullCount 0)).inter
    (measurableSet_le ((measurable_of_countable
      (fun k : ℕ => √(6 * (k : ℝ) * Real.log (t + 1)))).comp (measurable_pullCount 0))
      (UCB.measurable_rewardSum 0))

private theorem measurable_starArm (g : ℕ → ℝ) (t : ℕ) : Measurable (starArm g t) :=
  Measurable.ite (measurableSet_lt ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_pullCount 1)) measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (UCB.measurable_rewardSum 1))
      measurable_const (Measurable.ite (measurableSet_cond t) measurable_const measurable_const))

private theorem measurable_testArm (t : ℕ) : Measurable (testArm t) :=
  Measurable.ite (measurableSet_cond t) measurable_const measurable_const

/-! ### Expectations -/

-- The expected number of plays of an arm under the canonical law, on the stacks.
private theorem integral_pullCount_eq (ν : StochasticBandit 2) (π : Policy 2)
    {f : ∀ t, History 2 t → Fin 2} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (i : Fin 2) (n : ℕ) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n =
      ∫ x, (pullCount i (detRun f x n) : ℝ) ∂UCB.stackLaw ν := by
  have hk : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t) := fun t => by
    ext1 h
    rw [Kernel.deterministic_apply, hπ]
  exact integral_canonicalLaw_eq_integral_detRun ν π hf hk n
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))

-- A pathwise bound by a constant and two sums of indicators integrates to the constant plus the
-- sums of bounds on their probabilities.
private theorem integral_le_of_pathwise {α ι κ : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {T : α → ℝ} (hT : Integrable T μ) (c : ℝ)
    (S : Finset ι) (E : ι → Set α) (hE : ∀ p, MeasurableSet (E p)) (q : ι → ℝ)
    (hq : ∀ p ∈ S, μ.real (E p) ≤ q p)
    (S' : Finset κ) (E' : κ → Set α) (hE' : ∀ p, MeasurableSet (E' p)) (q' : κ → ℝ)
    (hq' : ∀ p ∈ S', μ.real (E' p) ≤ q' p)
    (hpath : ∀ x, T x ≤ c + ∑ p ∈ S, (E p).indicator 1 x + ∑ p ∈ S', (E' p).indicator 1 x) :
    ∫ x, T x ∂μ ≤ c + ∑ p ∈ S, q p + ∑ p ∈ S', q' p := by
  have hI : ∀ p, Integrable ((E p).indicator (1 : α → ℝ)) μ := fun p =>
    (integrable_const (1 : ℝ)).indicator (hE p)
  have hI' : ∀ p, Integrable ((E' p).indicator (1 : α → ℝ)) μ := fun p =>
    (integrable_const (1 : ℝ)).indicator (hE' p)
  have hS : Integrable (fun x => ∑ p ∈ S, (E p).indicator (1 : α → ℝ) x) μ :=
    integrable_finsetSum _ fun p _ => hI p
  have hS' : Integrable (fun x => ∑ p ∈ S', (E' p).indicator (1 : α → ℝ) x) μ :=
    integrable_finsetSum _ fun p _ => hI' p
  have heq : ∫ x, (c + ∑ p ∈ S, (E p).indicator (1 : α → ℝ) x +
      ∑ p ∈ S', (E' p).indicator (1 : α → ℝ) x) ∂μ =
      c + ∑ p ∈ S, μ.real (E p) + ∑ p ∈ S', μ.real (E' p) := by
    have hcS : Integrable (fun x => c + ∑ p ∈ S, (E p).indicator (1 : α → ℝ) x) μ :=
      (integrable_const c).add hS
    rw [integral_add hcS hS', integral_add (integrable_const c) hS,
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun p _ => hI p,
      integral_finsetSum _ fun p _ => hI' p]
    rw [sum_congr rfl fun p _ => integral_indicator_one (μ := μ) (hE p),
      sum_congr rfl fun p _ => integral_indicator_one (μ := μ) (hE' p)]
  calc ∫ x, T x ∂μ ≤ ∫ x, (c + ∑ p ∈ S, (E p).indicator (1 : α → ℝ) x +
        ∑ p ∈ S', (E' p).indicator (1 : α → ℝ) x) ∂μ :=
        integral_mono hT (((integrable_const c).add hS).add hS') hpath
    _ = c + ∑ p ∈ S, μ.real (E p) + ∑ p ∈ S', μ.real (E' p) := heq
    _ ≤ c + ∑ p ∈ S, q p + ∑ p ∈ S', q' p := by
        gcongr with p hp p hp
        · exact hq p hp
        · exact hq' p hp

-- The number of plays of an arm, on the stacks, is integrable.
private theorem integrable_pullCount_detRun (ν : StochasticBandit 2)
    {f : ∀ t, History 2 t → Fin 2} (hf : ∀ t, Measurable (f t)) (i : Fin 2) (n : ℕ) :
    Integrable (fun x : ℕ → Fin 2 → ℝ => (pullCount i (detRun f x n) : ℝ)) (UCB.stackLaw ν) :=
  (integrable_const (n : ℝ)).mono' ((measurable_of_countable Nat.cast).comp
    ((measurable_pullCount i).comp (measurable_detRun hf n))).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le i _)

-- The choices of the two policies.
private theorem starArm_eq_one {g : ℕ → ℝ} {t : ℕ} {h : History 2 t} (h1 : starArm g t h = 1) :
    (pullCount 1 h : ℝ) < g t ∨ 0 ≤ UCB.rewardSum 1 h ∨ (1 ≤ pullCount 0 h ∧
      √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h) := by
  unfold starArm at h1
  split_ifs at h1 with ha hb hc
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hc)
  · exact absurd h1 (by decide)

private theorem starArm_eq_zero {g : ℕ → ℝ} {t : ℕ} {h : History 2 t} (h0 : starArm g t h = 0) :
    g t ≤ pullCount 1 h ∧ UCB.rewardSum 1 h < 0 ∧ ¬ (1 ≤ pullCount 0 h ∧
      √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h) := by
  unfold starArm at h0
  split_ifs at h0 with ha hb hc
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact ⟨not_lt.1 ha, not_le.1 hb, hc⟩

private theorem testArm_eq_one {t : ℕ} {h : History 2 t} (h1 : testArm t h = 1) :
    1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h := by
  unfold testArm at h1
  split_ifs at h1 with hc
  · exact hc
  · exact absurd h1 (by decide)

private theorem testArm_eq_zero {t : ℕ} {h : History 2 t} (h0 : testArm t h = 0) :
    ¬ (1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h) := by
  unfold testArm at h0
  split_ifs at h0 with hc
  · exact absurd h0 (by decide)
  · exact hc

-- The measurability of the events on the stacks.
private theorem measurable_stackSum (j : Fin 2) (s : ℕ) :
    Measurable fun y : ℕ → Fin 2 → ℝ => ∑ k ∈ range s, y k j :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply j).comp (measurable_pi_apply k)

-- Under the reference parameter, the regret is the expected number of plays of arm `1`.
private theorem regret_ref_eq (ν₀ : StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1) (π : Policy 2)
    {f : ∀ t, History 2 t → Fin 2} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) (n : ℕ) :
    regret ν₀ π n = ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂UCB.stackLaw ν₀ := by
  obtain ⟨⟨hm0, hm1⟩, -⟩ := gaussian_bandit ν₀ h₀
  have hg : ∀ c : ℝ, Integrable (fun x : ℝ => x) (gaussianReal c 1) := fun c =>
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hf₀ : ν₀.HasFiniteMeans := fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [h₀.1]; exact hg _
    · rw [h₀.2]; exact hg _
  rw [GaussianCommitComparison.regret_two_eq ν₀ π n 0 1 (by rw [hm0, hm1]; norm_num) hf₀, hm0, hm1,
    integral_pullCount_eq ν₀ π hf hπ 1 n]
  ring

-- Under the reference parameter, the rounds that play arm `1` because the sum of the rewards of
-- arm `0` is large are at most `1` in expectation.
private theorem integral_card_cond_le (ν₀ : StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1) (n : ℕ) :
    ∀ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)),
      (UCB.stackLaw ν₀).real {y : ℕ → Fin 2 → ℝ |
        √(6 * (p.2 : ℕ) * Real.log (p.1 + 1)) ≤ ∑ k ∈ range p.2, y k 0} ≤
        1 / ((p.1 : ℝ) + 1) ^ 3 := by
  intro p hp
  obtain ⟨-, hp2⟩ := mem_sigma.1 hp
  exact prob_sum_zero_ge ν₀ h₀ (mem_Icc.1 hp2).1
    (by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)])

-- If the policy plays arm `0` only when the sum of the rewards of arm `0` is below its threshold,
-- then under the parameter with means `1 / √N` and `b` it plays arm `0` at most `24 N log n + 2`
-- times in expectation.
private theorem integral_pullCount_zero_le_log (ν : StochasticBandit 2) (π : Policy 2)
    {f : ∀ t, History 2 t → Fin 2} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t h, π.kernel t h = Measure.dirac (f t h)) {N : ℕ} (hN : 4 ≤ N) {b : ℝ}
    (hν : ν.law 0 = gaussianReal (1 / √N) 1 ∧ ν.law 1 = gaussianReal b 1)
    (hf0 : ∀ t (h : History 2 t), f t h = 0 → ¬ (1 ≤ pullCount 0 h ∧
      √(6 * pullCount 0 h * Real.log (t + 1)) ≤ UCB.rewardSum 0 h)) (n : ℕ) :
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π n ≤ 24 * N * Real.log n + 2 := by
  rw [integral_pullCount_eq ν π hf hπ 0 n]
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hn : n ≤ 1
  · have hlog : Real.log n = 0 := by interval_cases n <;> simp
    rw [hlog]
    calc ∫ x, (pullCount 0 (detRun f x n) : ℝ) ∂UCB.stackLaw ν ≤ ∫ _x, (n : ℝ) ∂UCB.stackLaw ν :=
          integral_mono (integrable_pullCount_detRun ν hf 0 n) (integrable_const _) fun x => by
            exact_mod_cast pullCount_le 0 _
      _ ≤ 24 * N * 0 + 2 := by
          rw [integral_const, probReal_univ, one_smul]
          have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
          linarith
  push Not at hn
  set M : ℝ := 24 * N * Real.log n with hMdef
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n from hn))
  have hlog2 : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hM : 1 ≤ M := by nlinarith
  have hε : 0 < 1 / √(N : ℝ) := by positivity
  have hε2 : (1 / √(N : ℝ)) ^ 2 = 1 / N := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  set E : (Σ _ : ℕ, ℕ) → Set (ℕ → Fin 2 → ℝ) := fun p => {y | M ≤ (p.2 : ℕ) ∧
    ∑ k ∈ range p.2, y k 0 < √(6 * (p.2 : ℕ) * Real.log (p.1 + 1))} with hE
  have hEm : ∀ p, MeasurableSet (E p) := fun p =>
    (MeasurableSet.const _).inter (measurableSet_lt (measurable_stackSum 0 p.2) measurable_const)
  have hpath : ∀ x, (pullCount 0 (detRun f x n) : ℝ) ≤ (M + 1) +
      ∑ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)), (E p).indicator 1 x +
      ∑ _p ∈ (∅ : Finset ℕ), (∅ : Set (ℕ → Fin 2 → ℝ)).indicator 1 x := by
    intro x
    rw [sum_empty, add_zero, sum_sigma]
    exact card_arm0_le' f x n hM fun t _ h0 => hf0 t _ h0
  have hq : ∀ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)),
      (UCB.stackLaw ν).real (E p) ≤ 1 / ((p.1 : ℝ) + 1) ^ 3 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sigma.1 hp
    have ht : (p.1 : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hp1
    refine prob_sum_zero_lt ν hν hε (by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]) ?_
      (mem_Icc.1 hp2).1
    rw [hε2, hMdef]
    have : Real.log ((p.1 : ℝ) + 1) ≤ Real.log n :=
      Real.log_le_log (by positivity) ht
    field_simp
    linarith
  have h := integral_le_of_pathwise (UCB.stackLaw ν) (integrable_pullCount_detRun ν hf 0 n)
    (M + 1) ((range n).sigma fun t => (Icc 1 t : Finset ℕ)) E hEm
    (fun p => 1 / ((p.1 : ℝ) + 1) ^ 3) hq (∅ : Finset ℕ) (fun _ => ∅)
    (fun _ => MeasurableSet.empty) (fun _ => 0) (by simp) hpath
  rw [sum_empty, add_zero, sum_sigma] at h
  have := sum_sum_inv_cube_le n
  linarith

/-- **A policy in the class of the lower bound has regret at most `8 log log n + 8` under the
reference parameter.** For $j \ge 1$ let $n_j = 2^{2^j}$ and $b_j = \sqrt{2^j / j}$, and for a round
$r \ge 1$ let $J(r)$ be the least $j \ge 1$ with $r \le n_{j+1}$. Let $\nu_0$ be the two-armed
bandit whose arms have the Gaussian laws $\mathcal N(0, 1)$ and $\mathcal N(-1, 1)$, and for
$i \ge 1$ let $\nu_i$ be the two-armed bandit whose arms have the laws
$\mathcal N(1 / \sqrt{n_i}, 1)$ and $\mathcal N(b_i, 1)$. Consider the policy that, in round
$r = 1, 2, \dots$, with $T_a$ the number of earlier rounds in which arm $a$ is played and $S_a$ the
sum of their rewards, plays

* arm $1$ if $T_1 < 4 \log r / b_{J(r)}^2$; * otherwise arm $1$ if $S_1 \ge 0$; * otherwise arm $1$
if $T_0 \ge 1$ and $S_0 \ge \sqrt{6 T_0 \log r}$; * otherwise arm $0$.

Let $R_0(n)$ be its regret after $n$ rounds on $\nu_0$, $n$ times the larger mean minus the expected
sum of the rewards, and let $E_i[T_0(n)]$ be the expected number of rounds among the first $n$ in
which it plays arm $0$ on $\nu_i$. Then

1. $R_0(n) \le 8 \log \log n + 8$ for every $n \ge 2$;
2. $E_i[T_0(n)] \le 2$ for every $i \ge 1$ and every $n \le n_{i+1}$;
3. $E_i[T_0(n)] \le 24 \, n_i \log n + 2$ for every $i \ge 1$ and every $n \ge 1$.

By item 2, $E_i[T_0(n_i)] \le 2 \le \sqrt{n_i}$ for every $i \ge 1$: the policy is in the class of
policies with $E_i[T_0(n_i)] \le C \sqrt{n_i}$ for every $i \ge 1$, with $C = 1$, in which no policy
has bounded regret on $\nu_0$. By item 3 its regret $(b_i - 1 / \sqrt{n_i}) E_i[T_0(n)]$ on every
$\nu_i$ grows at most logarithmically.

Source: derived here. Background: [T. Lattimore and R. Munos, *Bounded regret for finite-armed
structured bandits*, Advances in Neural Information Processing Systems 27,
2014][lattimore2014bounded] (read: Section 8, p. 9, and Appendix A, pp. 10–12), which asks, without
naming a class of policies, whether the optimal regret of some problem grows more slowly than the
logarithm of the horizon without being bounded; its Theorem 13 and Remark 14 (p. 12) give, on
another family of two-armed bandits, an algorithm for which the regret at $\theta = 0$ and $\theta$
times the regret at every $\theta > 0$ are $O(\log \log n)$.

In Lean, rounds are counted from $0$: the kernel of index $t$ chooses round $r = t + 1$ from the
history of the first $t$ rounds, so that $\log r$ is written $\log (t + 1)$, and $J(r)$ is written
$\max(1, j)$, where $j$ is the largest $j \le r$ with $n_j < r$, or $0$ if there is none. -/
theorem structuredLogLog_regret_le (π : Policy 2) (ν₀ : StochasticBandit 2)
    (ν : ℕ → StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1) :
    let N : ℕ → ℕ := fun j => 2 ^ 2 ^ j
    let b : ℕ → ℝ := fun j => √(2 ^ j / j)
    let J : ℕ → ℕ := fun r => max 1 (Nat.findGreatest (fun j => N j < r) r)
    (∀ i, 1 ≤ i →
      (ν i).law 0 = gaussianReal (1 / √(N i)) 1 ∧ (ν i).law 1 = gaussianReal (b i) 1) →
    (∀ t (h : History 2 t), π.kernel t h = Measure.dirac
      (if (pullCount 1 h : ℝ) < 4 * Real.log (t + 1) / b (J (t + 1)) ^ 2 then 1
      else if 0 ≤ ∑ s, (if (h s).1 = 1 then (h s).2 else 0) then 1
      else if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
        ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
      else 0)) →
    (∀ n, 2 ≤ n → regret ν₀ π n ≤ 8 * Real.log (Real.log n) + 8) ∧
    (∀ i, 1 ≤ i → ∀ n ≤ N (i + 1), ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (ν i) π n ≤ 2) ∧
    (∀ i, 1 ≤ i → ∀ n, ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (ν i) π n ≤
      24 * N i * Real.log n + 2) := by
  intro N b J hν hπ
  set g : ℕ → ℝ := fun t =>
    4 * Real.log (t + 1) / √(2 ^ epoch (t + 1) / (epoch (t + 1) : ℝ)) ^ 2 with hg
  have hπ' : ∀ t h, π.kernel t h = Measure.dirac (starArm g t h) := hπ
  have hf := measurable_starArm g
  refine ⟨fun n hn => ?_, fun i hi n hn => ?_, fun i hi n => ?_⟩
  · -- The reference parameter.
    rw [regret_ref_eq ν₀ h₀ π hf hπ' n]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hll : -(3 / 8 : ℝ) ≤ Real.log (Real.log n) :=
      log_log_two_ge.trans (Real.log_le_log hlog2 hlogn)
    by_cases hn4 : n ≤ 3
    · calc ∫ x, (pullCount 1 (detRun (starArm g) x n) : ℝ) ∂UCB.stackLaw ν₀
          ≤ ∫ _x, (n : ℝ) ∂UCB.stackLaw ν₀ :=
            integral_mono (integrable_pullCount_detRun ν₀ hf 1 n) (integrable_const _)
              fun x => by exact_mod_cast pullCount_le 1 _
        _ ≤ 8 * Real.log (Real.log n) + 8 := by
            rw [integral_const, probReal_univ, one_smul]
            have : (n : ℝ) ≤ 3 := by exact_mod_cast hn4
            linarith
    push Not at hn4
    set G : ℝ := 8 * epoch n * Real.log 2 with hG
    have hG0 : 0 ≤ G := by positivity
    set E1 : ℕ → Set (ℕ → Fin 2 → ℝ) := fun s => {y | 0 ≤ ∑ k ∈ range s, y k 1} with hE1
    set E2 : (Σ _ : ℕ, ℕ) → Set (ℕ → Fin 2 → ℝ) := fun p =>
      {y | √(6 * (p.2 : ℕ) * Real.log (p.1 + 1)) ≤ ∑ k ∈ range p.2, y k 0} with hE2
    have hpath : ∀ x, (pullCount 1 (detRun (starArm g) x n) : ℝ) ≤ (G + 1) +
        ∑ s ∈ range n, (E1 s).indicator 1 x +
        ∑ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)), (E2 p).indicator 1 x := by
      intro x
      rw [sum_sigma]
      set F := starArm g
      have hsub : (range n).filter (fun t => F t (detRun F x t) = 1) ⊆
          ((range n).filter fun t =>
            F t (detRun F x t) = 1 ∧ (pullCount 1 (detRun F x t) : ℝ) < G) ∪
          ((range n).filter fun t =>
            F t (detRun F x t) = 1 ∧ 0 ≤ UCB.rewardSum 1 (detRun F x t)) ∪
          ((range n).filter fun t => 1 ≤ pullCount 0 (detRun F x t) ∧
            √(6 * pullCount 0 (detRun F x t) * Real.log (t + 1)) ≤
              UCB.rewardSum 0 (detRun F x t)) := by
        intro t ht
        obtain ⟨htn, h1⟩ := mem_filter.1 ht
        have hgt : g t ≤ G := (force_le t).trans (by
          have := epoch_mono (show t + 1 ≤ n from mem_range.1 htn)
          have h' : (epoch (t + 1) : ℝ) ≤ epoch n := by exact_mod_cast this
          rw [hG]
          gcongr)
        simp only [mem_union, mem_filter]
        rcases starArm_eq_one h1 with ha | hb | hc
        · exact Or.inl (Or.inl ⟨htn, h1, ha.trans_le hgt⟩)
        · exact Or.inl (Or.inr ⟨htn, h1, hb⟩)
        · exact Or.inr ⟨htn, hc⟩
      have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      rw [pullCount_detRun_eq_card]
      have hA := card_lt_le F x (i := 1) n hG0
      have hB := card_sum_nonneg_le F x n
      have hC := card_cond_le F x n
      have hc' : ((((range n).filter fun t => F t (detRun F x t) = 1).card : ℕ) : ℝ) ≤ _ :=
        Nat.cast_le.2 hc
      push_cast at hc'
      linarith
    have h := integral_le_of_pathwise (UCB.stackLaw ν₀)
      (integrable_pullCount_detRun ν₀ hf 1 n) (G + 1) (range n) E1
      (fun s => measurableSet_le measurable_const (measurable_stackSum 1 s))
      (fun s => Real.exp (-(s : ℝ) / 2)) (fun s _ => prob_sum_one_nonneg ν₀ h₀ s)
      ((range n).sigma fun t => (Icc 1 t : Finset ℕ)) E2
      (fun p => measurableSet_le measurable_const (measurable_stackSum 0 p.2))
      (fun p => 1 / ((p.1 : ℝ) + 1) ^ 3) (integral_card_cond_le ν₀ h₀ n) hpath
    rw [sum_sigma] at h
    have h1 := sum_exp_neg_half_le n
    have h2 := sum_sum_inv_cube_le n
    -- `8 J log 2 + 5 ≤ 8 log log n + 8`.
    have hJ := two_pow_epoch_mul_log_le hn4
    have hJ' : epoch n * Real.log 2 + Real.log (Real.log 2) ≤ Real.log (Real.log n) := by
      have := Real.log_le_log (by positivity) hJ
      rwa [Real.log_mul (by positivity) hlog2.ne', Real.log_pow] at this
    have := log_log_two_ge
    rw [hG] at h
    linarith
  · -- The shifted parameter, up to the end of epoch `i`.
    rw [integral_pullCount_eq (ν i) π hf hπ' 0 n]
    have hbi : b i ^ 2 = 2 ^ i / i := sq_b i
    have hb2 : 2 ≤ b i ^ 2 := by
      rw [hbi]
      have := b_sq_mono le_rfl hi
      norm_num at this
      exact this
    set L : ℕ → ℝ := fun t => 4 * Real.log (t + 1) / b i ^ 2 with hL
    set E : (Σ _ : ℕ, ℕ) → Set (ℕ → Fin 2 → ℝ) := fun p =>
      {y | L p.1 ≤ (p.2 : ℕ) ∧ ∑ k ∈ range p.2, y k 1 < 0} with hE
    have hpath : ∀ x, (pullCount 0 (detRun (starArm g) x n) : ℝ) ≤ 0 +
        ∑ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)), (E p).indicator 1 x +
        ∑ _p ∈ (∅ : Finset ℕ), (∅ : Set (ℕ → Fin 2 → ℝ)).indicator 1 x := by
      intro x
      rw [sum_empty, add_zero, zero_add, sum_sigma]
      refine card_arm0_le (starArm g) x n L fun t ht h0 => ?_
      obtain ⟨h1, h2, -⟩ := starArm_eq_zero h0
      exact ⟨(force_ge hi ((show t + 1 ≤ n by omega).trans hn)).trans h1, h2⟩
    have h := integral_le_of_pathwise (UCB.stackLaw (ν i))
      (integrable_pullCount_detRun (ν i) hf 0 n) 0
      ((range n).sigma fun t => (Icc 1 t : Finset ℕ)) E
      (fun p => (MeasurableSet.const _).inter
        (measurableSet_lt (measurable_stackSum 1 p.2) measurable_const))
      (fun p => if L p.1 ≤ (p.2 : ℕ) then Real.exp (-((p.2 : ℕ) * (b i ^ 2 / 2))) else 0)
      (fun p hp => prob_sum_one_neg (ν i) (hν i hi) (Real.sqrt_nonneg _) (L p.1)
        (mem_Icc.1 (mem_sigma.1 hp).2).1)
      (∅ : Finset ℕ) (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ => 0) (by simp) hpath
    rw [sum_empty, add_zero, zero_add, sum_sigma] at h
    refine h.trans (sum_sum_ite_exp_le n L (c := b i ^ 2 / 2) (by linarith) fun t => ?_)
    simp only [hL]
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  · -- The shifted parameter, for every horizon.
    have hN : 4 ≤ N i := by
      change 2 ^ 2 ≤ 2 ^ 2 ^ i
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := Nat.one_lt_two_pow_iff.2 (show i ≠ 0 by omega); omega)
    exact integral_pullCount_zero_le_log (ν i) π hf hπ' hN (hν i hi)
      (fun t h h0 => (starArm_eq_zero h0).2.2) n

/-- **With consistency alone, the regret under the reference parameter can stay bounded.** For
$j \ge 1$ let $n_j = 2^{2^j}$. Let $\nu_0$ be the two-armed bandit whose arms have the Gaussian laws
$\mathcal N(0, 1)$ and $\mathcal N(-1, 1)$, and for $i \ge 1$ let $\nu_i$ be the two-armed bandit
whose arms have the laws $\mathcal N(1 / \sqrt{n_i}, 1)$ and $\mathcal N(\sqrt{2^i / i}, 1)$.
Consider the policy that, in round $r = 1, 2, \dots$, with $T_0$ the number of earlier rounds in
which arm $0$ is played and $S_0$ the sum of their rewards, plays arm $1$ if $T_0 \ge 1$ and
$S_0 \ge \sqrt{6 T_0 \log r}$, and arm $0$ otherwise. Let $R_0(n)$ be its regret after $n$ rounds on
$\nu_0$, $n$ times the larger mean minus the expected sum of the rewards, and let $E_i[T_0(n)]$ be
the expected number of rounds among the first $n$ in which it plays arm $0$ on $\nu_i$. Then

1. $R_0(n) \le 1$ for every $n$;
2. $E_i[T_0(n)] \le 24 \, n_i \log n + 2$ for every $i \ge 1$ and every $n \ge 1$.

So its regret on every $\nu_i$ grows at most logarithmically, while its regret on $\nu_0$ stays
bounded. By the lower bound for the class of policies with $E_i[T_0(n_i)] \le C \sqrt{n_i}$ for
every $i \ge 1$, it is in no such class: the class cannot be replaced by consistency alone.

Source: derived here. Background: [T. Lattimore and R. Munos, *Bounded regret for finite-armed
structured bandits*, Advances in Neural Information Processing Systems 27,
2014][lattimore2014bounded] (read: Appendix A, pp. 10–12), whose Theorem 12 (p. 11), stated without
proof, says that bounded regret under a reference parameter like this one forces a regret of at
least a constant times $n_i$ times the gap on $\nu_i$.

In Lean, rounds are counted from $0$: the kernel of index $t$ chooses round $r = t + 1$ from the
history of the first $t$ rounds, so that $\log r$ is written $\log (t + 1)$. -/
theorem structuredLogLog_consistent_regret_le (π : Policy 2) (ν₀ : StochasticBandit 2)
    (ν : ℕ → StochasticBandit 2)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1) :
    let N : ℕ → ℕ := fun j => 2 ^ 2 ^ j
    (∀ i, 1 ≤ i → (ν i).law 0 = gaussianReal (1 / √(N i)) 1 ∧
      (ν i).law 1 = gaussianReal √(2 ^ i / i) 1) →
    (∀ t (h : History 2 t), π.kernel t h = Measure.dirac
      (if 1 ≤ pullCount 0 h ∧ √(6 * pullCount 0 h * Real.log (t + 1)) ≤
        ∑ s, (if (h s).1 = 0 then (h s).2 else 0) then 1
      else 0)) →
    (∀ n, regret ν₀ π n ≤ 1) ∧
    (∀ i, 1 ≤ i → ∀ n, ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (ν i) π n ≤
      24 * N i * Real.log n + 2) := by
  intro N hν hπ
  have hπ' : ∀ t h, π.kernel t h = Measure.dirac (testArm t h) := hπ
  have hf := measurable_testArm
  refine ⟨fun n => ?_, fun i hi n => ?_⟩
  · rw [regret_ref_eq ν₀ h₀ π hf hπ' n]
    set E2 : (Σ _ : ℕ, ℕ) → Set (ℕ → Fin 2 → ℝ) := fun p =>
      {y | √(6 * (p.2 : ℕ) * Real.log (p.1 + 1)) ≤ ∑ k ∈ range p.2, y k 0} with hE2
    have hpath : ∀ x, (pullCount 1 (detRun testArm x n) : ℝ) ≤ 0 +
        ∑ p ∈ (range n).sigma (fun t => (Icc 1 t : Finset ℕ)), (E2 p).indicator 1 x +
        ∑ _p ∈ (∅ : Finset ℕ), (∅ : Set (ℕ → Fin 2 → ℝ)).indicator 1 x := by
      intro x
      rw [sum_empty, add_zero, zero_add, sum_sigma, pullCount_detRun_eq_card]
      refine le_trans (Nat.cast_le.2 (card_le_card fun t ht => ?_)) (card_cond_le testArm x n)
      obtain ⟨htn, h1⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨htn, testArm_eq_one h1⟩
    have h := integral_le_of_pathwise (UCB.stackLaw ν₀)
      (integrable_pullCount_detRun ν₀ hf 1 n) 0
      ((range n).sigma fun t => (Icc 1 t : Finset ℕ)) E2
      (fun p => measurableSet_le measurable_const (measurable_stackSum 0 p.2))
      (fun p => 1 / ((p.1 : ℝ) + 1) ^ 3) (integral_card_cond_le ν₀ h₀ n)
      (∅ : Finset ℕ) (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ => 0) (by simp) hpath
    rw [sum_empty, add_zero, zero_add, sum_sigma] at h
    linarith [sum_sum_inv_cube_le n]
  · have hN : 4 ≤ N i := by
      change 2 ^ 2 ≤ 2 ^ 2 ^ i
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := Nat.one_lt_two_pow_iff.2 (show i ≠ 0 by omega); omega)
    exact integral_pullCount_zero_le_log (ν i) π hf hπ' hN (hν i hi)
      (fun t h h0 => testArm_eq_zero h0) n

end Cslib.MachineLearning.Bandit
