/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration
import CSLibExt.MachineLearning.StochasticApproximation.Contraction
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stochastic shortest paths: when every policy is proper, and a weighted contraction

In a stochastic shortest path problem with finitely many nonterminal states and substochastic
transitions (`MDP.Substochastic`), every deterministic stationary policy is proper exactly when
some `ξ` satisfies `∑ y, p s a y * ξ y ≤ ξ s - 1` for all `s, a`, exactly when some `ξ > 0` and
`β < 1` satisfy `∑ y, p s a y * ξ y ≤ β * ξ s` (`forall_proper_iff`). The least such `ξ` in the
first form is the largest expected number of steps before termination, `J = 1 + max_a P J`.

Weights `ξ > 0` with `∑ y, p s a y * ξ y ≤ β * ξ s` make the Bellman operator `bellman M 1` and
every policy's operator `policyBellman M 1 σ` `β`-Lipschitz in the weighted maximum norm
`weightedMaxNorm ξ`, for every reward; for `β < 1`, `bellman M 1` has exactly one fixed point and
value iteration converges to it at rate `β ^ k` (`weightedMaxNorm_bellman_sub_le`). The
contraction toward the fixed point is the hypothesis of the asynchronous convergence theorems of
`Cslib.MachineLearning.StochasticApproximation.Contraction`.

The properness of a policy is read off the row sums `r k s = ∑ y, (P ^ k) s y` of the powers of
its transition matrix: the set of states with `r k s < 1` grows with `k`, and once two consecutive
sets agree they stay equal, so the set is everything at `k = |S|` as soon as it is everything at
some `k`.

That weights `ξ > 0` and `β < 1` with `∑ y, p s a y * ξ y ≤ β * ξ s` exist when every policy is
proper, and that such weights make the Bellman operators contractions in `weightedMaxNorm ξ`, are
known results of Bertsekas and Tsitsiklis (see the references); the known proof takes for the
weights the largest expected numbers of steps before termination (not read; unverified); the
converse directions and the minimality of that function are derived here.

## References

* D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*,
  Prentice Hall, 1989, Section 4.3, Exercise 3.3 and Eq. (3.21), pp. 325–326 (not read;
  unverified).
* D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific, 2022, Example 1.2.6,
  p. 17, and Section 3.5, p. 182 (not read; unverified).
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996,
  Proposition 2.2 (not read; unverified).
* Puterman, *Markov Decision Processes*, Section 6.2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology Matrix
open Cslib.MachineLearning.StochasticApproximation
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

variable {S A : Type*} [Fintype S] [DecidableEq S] {M : MDP S A ℝ}

-- The row sums of the powers of a policy's transition matrix.
private noncomputable def rowSum (M : MDP S A ℝ) (μ : S → A) (k : ℕ) (s : S) : ℝ :=
  ∑ y, (transitionMatrix M μ ^ k) s y

private lemma rowSum_succ (μ : S → A) (k : ℕ) (s : S) :
    rowSum M μ (k + 1) s = ∑ y, M.prob s (μ s) y * rowSum M μ k y := by
  simp only [rowSum, pow_succ', mul_sum]
  rw [sum_comm]
  rfl

private lemma rowSum_succ_le (hM : M.Substochastic) (μ : S → A) (k : ℕ) (s : S) :
    rowSum M μ (k + 1) s ≤ rowSum M μ k s := by
  have h0 := (transitionMatrix_pow_nonneg_and_sum_le hM μ k).1
  unfold rowSum
  rw [pow_succ]
  calc ∑ y, (transitionMatrix M μ ^ k * transitionMatrix M μ) s y
      = ∑ z, (transitionMatrix M μ ^ k) s z * ∑ y, M.prob z (μ z) y := by
        simp only [mul_sum]
        rw [sum_comm]
        rfl
    _ ≤ ∑ z, (transitionMatrix M μ ^ k) s z :=
        sum_le_sum fun z _ ↦ mul_le_of_le_one_right (h0 s z) (hM.2 z (μ z))

-- A state leaves the row sum `1` at step `k + 1` exactly when it may terminate at once or may
-- move to a state that left it at step `k`.
private lemma rowSum_succ_lt_one_iff (hM : M.Substochastic) (μ : S → A) (k : ℕ) (s : S) :
    rowSum M μ (k + 1) s < 1 ↔
      (∑ y, M.prob s (μ s) y < 1 ∨ ∃ y, rowSum M μ k y < 1 ∧ 0 < M.prob s (μ s) y) := by
  have hr1 : ∀ y, rowSum M μ k y ≤ 1 := (transitionMatrix_pow_nonneg_and_sum_le hM μ k).2
  have hp0 : ∀ y, 0 ≤ M.prob s (μ s) y := hM.1 s (μ s)
  rw [rowSum_succ]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have heq : ∀ y, M.prob s (μ s) y * rowSum M μ k y = M.prob s (μ s) y := by
      intro y
      rcases lt_or_ge (rowSum M μ k y) 1 with hy | hy
      · rw [le_antisymm (hc.2 y hy) (hp0 y), zero_mul]
      · rw [le_antisymm (hr1 y) hy, mul_one]
    rw [sum_congr rfl fun y _ ↦ heq y] at h
    linarith [hc.1]
  · rintro (h | ⟨y₀, hy₀, hp⟩)
    · exact lt_of_le_of_lt (sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hp0 y) (hr1 y)) h
    · refine lt_of_lt_of_le (sum_lt_sum (fun y _ ↦ mul_le_of_le_one_right (hp0 y) (hr1 y))
        ⟨y₀, mem_univ _, ?_⟩) ?_
      · exact mul_lt_of_lt_one_right hp hy₀
      · simpa only [mul_one] using hM.2 s (μ s)

-- If the row sums at some step are all below `1`, so are those at step `|S|`.
private lemma proper_of_exists_rowSum_lt_one (hM : M.Substochastic) (μ : S → A)
    (h : ∃ m, ∀ s, rowSum M μ m s < 1) : M.Proper μ := by
  classical
  set W : ℕ → Finset S := fun k ↦ univ.filter fun s ↦ rowSum M μ k s < 1 with hW
  have hmem : ∀ k s, s ∈ W (k + 1) ↔
      (∑ y, M.prob s (μ s) y < 1 ∨ ∃ y ∈ W k, 0 < M.prob s (μ s) y) := by
    intro k s
    simp only [hW, mem_filter, mem_univ, true_and]
    exact rowSum_succ_lt_one_iff hM μ k s
  have hdet : ∀ j k, W j = W k → W (j + 1) = W (k + 1) := by
    intro j k hjk
    ext s
    rw [hmem, hmem, hjk]
  have hmono : ∀ k, W k ⊆ W (k + 1) := by
    intro k s hs
    simp only [hW, mem_filter, mem_univ, true_and] at hs ⊢
    exact lt_of_le_of_lt (rowSum_succ_le hM μ k s) hs
  have hmono' : Monotone W := monotone_nat_of_le_succ hmono
  have hclaim : ∀ k, k ≤ (W k).card ∨ ∀ m, k ≤ m → W m = W k := by
    intro k
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k ih =>
      rcases ih with h | h
      · by_cases heq : W (k + 1) = W k
        · refine Or.inr fun m hm ↦ ?_
          induction m, hm using Nat.le_induction with
          | base => rfl
          | succ m _ ihm => rw [hdet m k (ihm.trans heq), heq]
        · exact Or.inl (lt_of_le_of_lt h (card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨hmono k, Ne.symm heq⟩)))
      · exact Or.inr fun m hm ↦ (h m (by omega)).trans (h (k + 1) (by omega)).symm
  obtain ⟨m₀, hm₀⟩ := h
  have huniv : W (Fintype.card S) = univ := by
    rcases hclaim (Fintype.card S) with hc | hc
    · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) hc)
    · have h1 : W (max m₀ (Fintype.card S)) = univ := by
        refine eq_univ_of_forall fun s ↦ hmono' (le_max_left _ _) ?_
        simp only [hW, mem_filter, mem_univ, true_and]
        exact hm₀ s
      rw [← hc _ (le_max_right _ _), h1]
  intro s
  have hs : s ∈ W (Fintype.card S) := huniv ▸ mem_univ s
  simp only [hW, mem_filter, mem_univ, true_and] at hs
  exact hs

-- A function with `P ξ ≤ ξ - 1` bounds the sums of the row sums, so the row sums fall below `1`.
private lemma proper_of_le_sub_one (hM : M.Substochastic) (μ : S → A) {ξ : S → ℝ}
    (hξ : ∀ s, ∑ y, M.prob s (μ s) y * ξ y ≤ ξ s - 1) : M.Proper μ := by
  set P := transitionMatrix M μ with hP
  have h0 : ∀ k s y, 0 ≤ (P ^ k) s y := fun k ↦ (transitionMatrix_pow_nonneg_and_sum_le hM μ k).1
  have hr1 : ∀ k s, rowSum M μ k s ≤ 1 := fun k ↦ (transitionMatrix_pow_nonneg_and_sum_le hM μ k).2
  -- The telescoping bound `∑_{j<k} r_j ≤ ξ - P^k ξ`.
  have htel : ∀ k s, ∑ j ∈ range k, rowSum M μ j s ≤ ξ s - (P ^ k *ᵥ ξ) s := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [sum_range_succ]
      have hstep : (P ^ (k + 1) *ᵥ ξ) s ≤ (P ^ k *ᵥ ξ) s - rowSum M μ k s := by
        rw [pow_succ, ← mulVec_mulVec]
        calc (P ^ k *ᵥ (P *ᵥ ξ)) s = ∑ y, (P ^ k) s y * (P *ᵥ ξ) y := rfl
          _ ≤ ∑ y, (P ^ k) s y * (ξ y - 1) :=
            sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hξ y) (h0 k s y)
          _ = (P ^ k *ᵥ ξ) s - rowSum M μ k s := by
            simp only [mul_sub, mul_one, sum_sub_distrib, rowSum]
            rfl
      linarith [ih s]
  -- `P^k ξ` is bounded below.
  set c := ∑ y, |ξ y| with hc
  have hlow : ∀ k s, -c ≤ (P ^ k *ᵥ ξ) s := by
    intro k s
    have hle : ∀ y, (P ^ k) s y ≤ 1 := fun y ↦
      (single_le_sum (fun z _ ↦ h0 k s z) (mem_univ y)).trans (hr1 k s)
    have : |(P ^ k *ᵥ ξ) s| ≤ c := by
      calc |(P ^ k *ᵥ ξ) s| = |∑ y, (P ^ k) s y * ξ y| := rfl
        _ ≤ ∑ y, |(P ^ k) s y * ξ y| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, |ξ y| := sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (h0 k s y)]
            exact mul_le_of_le_one_left (abs_nonneg _) (hle y)
    exact neg_le_of_abs_le this
  have hξc : ∀ s, ξ s ≤ c := fun s ↦
    (le_abs_self _).trans (single_le_sum (fun y _ ↦ abs_nonneg (ξ y)) (mem_univ s))
  -- With `m ≥ 2c`, the row sums at step `m` are below `1`.
  refine proper_of_exists_rowSum_lt_one hM μ ⟨⌈2 * c⌉₊, fun s ↦ ?_⟩
  set m := ⌈2 * c⌉₊
  have hanti : Antitone fun j ↦ rowSum M μ j s :=
    antitone_nat_of_succ_le fun j ↦ rowSum_succ_le hM μ j s
  have hsum : ((m + 1 : ℕ) : ℝ) * rowSum M μ m s ≤ ∑ j ∈ range (m + 1), rowSum M μ j s := by
    have h := sum_le_sum fun j (hj : j ∈ range (m + 1)) ↦
      (hanti (Nat.lt_succ_iff.1 (mem_range.1 hj)) : rowSum M μ m s ≤ rowSum M μ j s)
    rwa [sum_const, card_range, nsmul_eq_mul] at h
  have hb := htel (m + 1) s
  have hm : 2 * c ≤ m := Nat.le_ceil _
  have hc0 : 0 ≤ c := sum_nonneg fun y _ ↦ abs_nonneg _
  push_cast at hsum
  nlinarith [hlow (m + 1) s, hξc s, hr1 m s]

omit [DecidableEq S] in
private lemma monotone_policyBellman_one (hp : ∀ s a y, 0 ≤ M.prob s a y) (μ : S → A) :
    Monotone (policyBellman M 1 μ) := fun u v h s ↦ by
  simp only [policyBellman, qValue, one_mul]
  exact add_le_add_right (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (hp _ _ y)) _

variable [Fintype A] [Nonempty A]

/-- **When every policy of a stochastic shortest path problem is proper.** Let $S$ be a finite set
of nonterminal states and $A$ a finite nonempty set of actions, and let $p(s, a, y) \ge 0$ with
$\sum_y p(s, a, y) \le 1$ be the probability of moving from $s$ to $y$ under $a$, the missing mass
being the probability of terminating. For a map $\mu : S \to A$ let
$P_\mu(s, y) = p(s, \mu(s), y)$; $\mu$ is proper if every row of $P_\mu^{|S|}$ sums to less than
$1$. The expected number of steps before termination under $\mu$ from $s$ is
$E_\mu(s) = \lim_N \sum_{k < N} \sum_y P_\mu^k(s, y)$. Then:

1. every $\mu$ is proper exactly when some $\xi : S \to \mathbb{R}$ satisfies
   $\sum_y p(s, a, y)\, \xi(y) \le \xi(s) - 1$ for all $s$ and $a$;
2. every $\mu$ is proper exactly when some $\xi$ with $\xi(s) > 0$ for all $s$ and some
   $\beta < 1$ satisfy $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ for all $s$ and $a$;
3. if every $\mu$ is proper, there is $J : S \to \mathbb{R}$ with
   $J(s) = 1 + \max_a \sum_y p(s, a, y)\, J(y)$ and $J(s) \ge 1$ for every $s$, with
   $J \le \xi$ for every $\xi$ as in item 1 (so $J$ is the least such function), with
   $\sum_y p(s, a, y)\, J(y) \le \beta\, J(s)$ for all $s$ and $a$ for some $0 \le \beta < 1$, and
   with $E_\mu \le J$ for every $\mu$ and $E_\mu = J$ for some $\mu$: $J(s)$ is the largest
   expected number of steps before termination from $s$.

Source: the forward direction of item 2 is D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and
Distributed Computation: Numerical Methods*, Prentice Hall, 1989, Section 4.3, Exercise 3.3, pp.
325–326 (not read; unverified), there as the weights of a weighted maximum norm in which the Bellman
operators of all policies are contractions; D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd
ed., Athena Scientific, 2022, Example 1.2.6, p. 17, and Section 3.5, p. 182 (not read; unverified),
credits the same fact to D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena
Scientific, 1996, Proposition 2.2 (not read; unverified). The proof of that fact takes as weights
the largest expected number of steps before termination, which satisfies $\sum_y p(s, a, y)\, J(y)
\le J(s) - 1$, so the forward direction of item 1 and the function $J$ of item 3 are there as well
(not read; unverified). Derived here: the backward directions of items 1 and 2 and the bound $J \le
\xi$ of item 3. -/
theorem forall_proper_iff (hM : M.Substochastic) :
    ((∀ μ : S → A, M.Proper μ) ↔ ∃ ξ : S → ℝ, ∀ s a, ∑ y, M.prob s a y * ξ y ≤ ξ s - 1) ∧
    ((∀ μ : S → A, M.Proper μ) ↔ ∃ (ξ : S → ℝ) (β : ℝ), (∀ s, 0 < ξ s) ∧ β < 1 ∧
      ∀ s a, ∑ y, M.prob s a y * ξ y ≤ β * ξ s) ∧
    ((∀ μ : S → A, M.Proper μ) → ∃ J : S → ℝ,
      (∀ s, J s = 1 + univ.sup' univ_nonempty fun a ↦ ∑ y, M.prob s a y * J y) ∧
      (∀ s, 1 ≤ J s) ∧
      (∀ ξ : S → ℝ, (∀ s a, ∑ y, M.prob s a y * ξ y ≤ ξ s - 1) → ∀ s, J s ≤ ξ s) ∧
      (∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ s a, ∑ y, M.prob s a y * J y ≤ β * J s) ∧
      (∀ μ, sspValue ⟨fun _ _ ↦ 1, M.prob⟩ μ ≤ J) ∧
      ∃ μ, sspValue ⟨fun _ _ ↦ 1, M.prob⟩ μ = J) := by
  classical
  -- Item 3, from Bellman's equation for the unit rewards.
  have item3 : (∀ μ : S → A, M.Proper μ) → ∃ J : S → ℝ,
      (∀ s, J s = 1 + univ.sup' univ_nonempty fun a ↦ ∑ y, M.prob s a y * J y) ∧
      (∀ s, 1 ≤ J s) ∧
      (∀ ξ : S → ℝ, (∀ s a, ∑ y, M.prob s a y * ξ y ≤ ξ s - 1) → ∀ s, J s ≤ ξ s) ∧
      (∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ s a, ∑ y, M.prob s a y * J y ≤ β * J s) ∧
      (∀ μ, sspValue ⟨fun _ _ ↦ 1, M.prob⟩ μ ≤ J) ∧
      ∃ μ, sspValue ⟨fun _ _ ↦ 1, M.prob⟩ μ = J := by
    intro hall
    set M₁ : MDP S A ℝ := ⟨fun _ _ ↦ 1, M.prob⟩ with hM₁
    have hM₁s : M₁.Substochastic := hM
    have hall₁ : ∀ μ, M₁.Proper μ := hall
    obtain ⟨μ₀⟩ : Nonempty (S → A) := inferInstance
    obtain ⟨V, hV, -, -, -, hle, hgreedy⟩ :=
      bellman_ssp hM₁s ⟨μ₀, hall₁ μ₀⟩ fun μ hμ ↦ absurd (hall₁ μ) hμ
    obtain ⟨-, hval⟩ := (hgreedy (greedy M₁ 1 V)).1 (policyBellman_greedy V)
    have hbell : ∀ s, V s = 1 + univ.sup' univ_nonempty fun a ↦ ∑ y, M.prob s a y * V y := by
      intro s
      have h := congrFun hV s
      simp only [bellman, qValue, one_mul, hM₁] at h
      rw [← h, Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun x ↦ 1 + x)
        fun x y ↦ (max_add_add_left 1 x y).symm]
      exact congrArg _ (funext fun a ↦ by simp [qValue])
    have hge : ∀ s a, 1 + ∑ y, M.prob s a y * V y ≤ V s := fun s a ↦ by
      rw [hbell s]
      exact add_le_add_right (le_sup' (fun a ↦ ∑ y, M.prob s a y * V y) (mem_univ a)) 1
    -- Every unit-reward policy value lies below every function as in item 1.
    have hval_le : ∀ (μ : S → A) (ξ : S → ℝ),
        (∀ s a, ∑ y, M.prob s a y * ξ y ≤ ξ s - 1) → sspValue M₁ μ ≤ ξ := by
      intro μ ξ hξ
      have hmono := monotone_policyBellman_one (M := M₁) hM.1 μ
      have hmap : policyBellman M₁ 1 μ ξ ≤ ξ := fun s ↦ by
        simp only [policyBellman, qValue, one_mul, hM₁]
        linarith [hξ s (μ s)]
      have hanti := hmono.antitone_iterate_of_map_le hmap
      exact le_of_tendsto' (tendsto_policyBellman_iterate hM₁s (hall₁ μ) ξ) fun n ↦ by
        simpa only [Function.iterate_zero_apply] using hanti (Nat.zero_le n)
    -- Unit-reward policy values are nonnegative.
    have hval_nonneg : ∀ μ : S → A, 0 ≤ sspValue M₁ μ := by
      intro μ
      refine ge_of_tendsto' (tendsto_policyBellman_iterate hM₁s (hall₁ μ) 0) fun N s ↦ ?_
      rw [policyBellman_iterate_zero]
      simp only [Finset.sum_apply, Pi.zero_apply]
      refine sum_nonneg fun k _ ↦ sum_nonneg fun y _ ↦ mul_nonneg
        ((transitionMatrix_pow_nonneg_and_sum_le hM₁s μ k).1 s y) ?_
      simp [hM₁]
    have hV0 : ∀ s, 0 ≤ V s := fun s ↦ hval ▸ hval_nonneg _ s
    have hV1 : ∀ s, 1 ≤ V s := fun s ↦ by
      obtain ⟨a⟩ := ‹Nonempty A›
      have := hge s a
      have : 0 ≤ ∑ y, M.prob s a y * V y := sum_nonneg fun y _ ↦ mul_nonneg (hM.1 s a y) (hV0 y)
      linarith
    refine ⟨V, hbell, hV1, fun ξ hξ s ↦ ?_, ?_, fun μ ↦ hle μ (hall₁ μ),
      ⟨greedy M₁ 1 V, hval⟩⟩
    · rw [← hval]
      exact hval_le _ ξ hξ s
    · -- `β = 1 - 1 / K` with `K = 1 + ∑ V` above every `V s`.
      set K := 1 + ∑ t, V t with hK
      have hVK : ∀ s, V s ≤ K := fun s ↦ by
        have := single_le_sum (fun t _ ↦ hV0 t) (mem_univ s)
        linarith
      have hK1 : 1 ≤ K := by linarith [sum_nonneg fun t (_ : t ∈ univ) ↦ hV0 t]
      have hK0 : 0 < K := by linarith
      refine ⟨1 - 1 / K, by
        rw [sub_nonneg, div_le_one hK0]; exact hK1, by
        have : 0 < 1 / K := by positivity
        linarith, fun s a ↦ ?_⟩
      have h1 := hge s a
      have h2 : V s / K ≤ 1 := (div_le_one hK0).2 (hVK s)
      have e : (1 - 1 / K) * V s = V s - V s / K := by ring
      linarith
  -- Item 1, backward: properness from `P ξ ≤ ξ - 1`.
  have back1 : (∃ ξ : S → ℝ, ∀ s a, ∑ y, M.prob s a y * ξ y ≤ ξ s - 1) →
      ∀ μ : S → A, M.Proper μ := fun ⟨ξ, hξ⟩ μ ↦ proper_of_le_sub_one hM μ fun s ↦ hξ s (μ s)
  refine ⟨⟨fun h ↦ ?_, back1⟩, ⟨fun h ↦ ?_, fun ⟨ξ, β, hξ, hβ, hle⟩ ↦ back1 ?_⟩, item3⟩
  · obtain ⟨J, hJ, -⟩ := item3 h
    refine ⟨J, fun s a ↦ ?_⟩
    have := hJ s
    have := le_sup' (fun a ↦ ∑ y, M.prob s a y * J y) (mem_univ a)
    linarith
  · obtain ⟨J, -, hJ1, -, ⟨β, -, hβ1, hβ⟩, -⟩ := item3 h
    exact ⟨J, β, fun s ↦ by linarith [hJ1 s], hβ1, hβ⟩
  · -- Rescale `ξ` so that the margin `(1 - β) ξ` is at least `1`.
    set c := ∑ t, 1 / ((1 - β) * ξ t) with hc
    have hpos : ∀ t, 0 < (1 - β) * ξ t := fun t ↦ mul_pos (by linarith) (hξ t)
    have hc0 : 0 ≤ c := sum_nonneg fun t _ ↦ (one_div_pos.2 (hpos t)).le
    have hmargin : ∀ s, 1 ≤ (1 - β) * ξ s * c := fun s ↦ by
      have h := single_le_sum (fun t _ ↦ (one_div_pos.2 (hpos t)).le) (mem_univ s)
      have h' := mul_le_mul_of_nonneg_left h (hpos s).le
      rwa [mul_one_div_cancel (hpos s).ne'] at h'
    refine ⟨fun s ↦ c * ξ s, fun s a ↦ ?_⟩
    have h1 : ∑ y, M.prob s a y * (c * ξ y) = c * ∑ y, M.prob s a y * ξ y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (hle s a) hc0
    have h3 := hmargin s
    nlinarith

-- The weighted maximum norm over no coordinates is `0`.
omit [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] in
private lemma weightedMaxNorm_of_isEmpty [IsEmpty S] (ξ x : S → ℝ) : weightedMaxNorm ξ x = 0 :=
  Real.iSup_of_isEmpty _

-- One step moves a difference bounded by `c ξ` by at most `β ξ c`.
omit [DecidableEq S] [Fintype A] [Nonempty A] in
private lemma abs_qValue_sub_le_weighted (hp : ∀ s a y, 0 ≤ M.prob s a y) {ξ : S → ℝ} {β : ℝ}
    (hβ : ∀ s a, ∑ y, M.prob s a y * ξ y ≤ β * ξ s) {u v : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, |u y - v y| ≤ ξ y * c) (s : S) (a : A) :
    |qValue M 1 u s a - qValue M 1 v s a| ≤ β * ξ s * c := by
  have e : qValue M 1 u s a - qValue M 1 v s a = ∑ y, M.prob s a y * (u y - v y) := by
    simp only [qValue, one_mul, mul_sub, sum_sub_distrib]
    ring
  rw [e]
  calc |∑ y, M.prob s a y * (u y - v y)| ≤ ∑ y, |M.prob s a y * (u y - v y)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, M.prob s a y * (ξ y * c) := sum_le_sum fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp s a y)]
        exact mul_le_mul_of_nonneg_left (h y) (hp s a y)
    _ = (∑ y, M.prob s a y * ξ y) * c := by rw [sum_mul]; exact sum_congr rfl fun y _ ↦ by ring
    _ ≤ β * ξ s * c := mul_le_mul_of_nonneg_right (hβ s a) hc

omit [DecidableEq S] in
private lemma abs_bellman_sub_le_weighted (hp : ∀ s a y, 0 ≤ M.prob s a y) {ξ : S → ℝ} {β : ℝ}
    (hβ : ∀ s a, ∑ y, M.prob s a y * ξ y ≤ β * ξ s) {u v : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, |u y - v y| ≤ ξ y * c) (s : S) :
    |bellman M 1 u s - bellman M 1 v s| ≤ β * ξ s * c := by
  have hq := abs_qValue_sub_le_weighted hp hβ hc h s
  rw [abs_le]
  constructor
  · have : bellman M 1 v s ≤ bellman M 1 u s + β * ξ s * c := sup'_le _ _ fun a _ ↦ by
      have h1 := (abs_le.1 (hq a)).1
      have h2 : qValue M 1 u s a ≤ bellman M 1 u s := le_sup' (qValue M 1 u s) (mem_univ a)
      linarith
    linarith
  · have : bellman M 1 u s ≤ bellman M 1 v s + β * ξ s * c := sup'_le _ _ fun a _ ↦ by
      have h1 := (abs_le.1 (hq a)).2
      have h2 : qValue M 1 v s a ≤ bellman M 1 v s := le_sup' (qValue M 1 v s) (mem_univ a)
      linarith
    linarith

omit [DecidableEq S] in
/-- **Weights $\xi > 0$ with $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ make the Bellman
operators $\beta$-Lipschitz in the weighted maximum norm, and contractions when $\beta < 1$.** Let
$S$ be a finite set of states and $A$ a finite nonempty set of actions, with $p(s, a, y) \ge 0$ and
arbitrary real rewards $r(s, a)$. Let $T u(s) = \max_a (r(s, a) + \sum_y p(s, a, y) u(y))$ and, for
$\sigma : S \to A$, $T_\sigma u(s) = r(s, \sigma(s)) + \sum_y p(s, \sigma(s), y) u(y)$. Let
$\xi(s) > 0$ and $\beta$ be real with $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ for all $s$
and $a$, and let $\|u\|_\xi = \max_s |u(s)| / \xi(s)$. Then:

1. $\|Tu - Tv\|_\xi \le \beta \|u - v\|_\xi$ for all $u, v : S \to \mathbb{R}$;
2. $\|T_\sigma u - T_\sigma v\|_\xi \le \beta \|u - v\|_\xi$ for every $\sigma$ and all $u, v$;
3. if $\beta < 1$, then $T$ has exactly one fixed point $V^*$, and
   $\|T^k u - V^*\|_\xi \le \beta^k \|u - V^*\|_\xi$ for all $u$ and $k \ge 0$.

Source: items 1 and 2 are D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed
Computation: Numerical Methods*, Prentice Hall, 1989, Section 4.3, Exercise 3.3, pp. 325–326, with
the bound Eq. (3.21) (not read; unverified), there for the weights obtained when every policy is
proper; here for any weights $\xi > 0$ and any $\beta$ with
$\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$, any $p \ge 0$ and any rewards. D. P. Bertsekas,
*Abstract Dynamic Programming*, 3rd ed., Athena Scientific, 2022, Example 1.2.6, p. 17, and
Section 3.5, p. 182 (not read; unverified), credits the same fact to D. P. Bertsekas and
J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996, Proposition 2.2 (not read;
unverified). When $\xi$ is constant and $p(s, a, y) = \gamma P(s, a, y)$ with
$0 \le \gamma = \beta < 1$ and $\sum_y P(s, a, y) = 1$, item 1 is the contraction of the Bellman
operator of a discounted process, in Puterman, *Markov Decision Processes*, Section 6.2 (not read;
unverified). Derived here: item 3, from Banach's fixed point theorem. -/
theorem weightedMaxNorm_bellman_sub_le (hp : ∀ s a y, 0 ≤ M.prob s a y) {ξ : S → ℝ}
    (hξ : ∀ s, 0 < ξ s) {β : ℝ} (hβ : ∀ s a, ∑ y, M.prob s a y * ξ y ≤ β * ξ s) :
    (∀ u v, weightedMaxNorm ξ (bellman M 1 u - bellman M 1 v) ≤
      β * weightedMaxNorm ξ (u - v)) ∧
    (∀ (σ : S → A) u v, weightedMaxNorm ξ (policyBellman M 1 σ u - policyBellman M 1 σ v) ≤
      β * weightedMaxNorm ξ (u - v)) ∧
    (β < 1 → ∃ V, bellman M 1 V = V ∧ (∀ W, bellman M 1 W = W → W = V) ∧
      ∀ u (k : ℕ), weightedMaxNorm ξ ((bellman M 1)^[k] u - V) ≤
        β ^ k * weightedMaxNorm ξ (u - V)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun u v ↦ by simp [weightedMaxNorm_of_isEmpty],
      fun σ u v ↦ by simp [weightedMaxNorm_of_isEmpty], fun _ ↦ ⟨0, funext isEmptyElim,
        fun W _ ↦ funext isEmptyElim, fun u k ↦ by simp [weightedMaxNorm_of_isEmpty]⟩⟩
  have hβ0 : 0 ≤ β := by
    obtain ⟨s⟩ := hS
    obtain ⟨a⟩ := ‹Nonempty A›
    have h := (sum_nonneg fun y _ ↦ mul_nonneg (hp s a y) (hξ y).le).trans (hβ s a)
    exact nonneg_of_mul_nonneg_left h (hξ s)
  have hN : ∀ u v : S → ℝ, ∀ y, |u y - v y| ≤ ξ y * weightedMaxNorm ξ (u - v) := fun u v y ↦
    abs_le_mul_weightedMaxNorm hξ (u - v) y
  have item1 : ∀ u v, weightedMaxNorm ξ (bellman M 1 u - bellman M 1 v) ≤
      β * weightedMaxNorm ξ (u - v) := fun u v ↦ by
    refine weightedMaxNorm_le hξ (mul_nonneg hβ0 (weightedMaxNorm_nonneg hξ _)) fun s ↦ ?_
    have := abs_bellman_sub_le_weighted hp hβ (weightedMaxNorm_nonneg hξ _) (hN u v) s
    simp only [Pi.sub_apply]
    linarith
  have item2 : ∀ (σ : S → A) u v,
      weightedMaxNorm ξ (policyBellman M 1 σ u - policyBellman M 1 σ v) ≤
        β * weightedMaxNorm ξ (u - v) := fun σ u v ↦ by
    refine weightedMaxNorm_le hξ (mul_nonneg hβ0 (weightedMaxNorm_nonneg hξ _)) fun s ↦ ?_
    have := abs_qValue_sub_le_weighted hp hβ (weightedMaxNorm_nonneg hξ _) (hN u v) s (σ s)
    simp only [Pi.sub_apply, policyBellman]
    linarith
  refine ⟨item1, item2, fun hβ1 ↦ ?_⟩
  -- A fixed point, from Banach's theorem for `x ↦ T (ξ x) / ξ` in the sup metric.
  set f : (S → ℝ) → S → ℝ := fun x s ↦ bellman M 1 (fun t ↦ ξ t * x t) s / ξ s with hf
  have hcontr : ContractingWith β.toNNReal f := by
    refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    refine (dist_pi_le_iff (by positivity)).2 fun s ↦ ?_
    have hxy : ∀ t, |ξ t * x t - ξ t * y t| ≤ ξ t * dist x y := fun t ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (hξ t)]
      have hd : |x t - y t| ≤ dist x y := by
        simpa [Real.dist_eq] using dist_le_pi_dist x y t
      exact mul_le_mul_of_nonneg_left hd (hξ t).le
    have h := abs_bellman_sub_le_weighted hp hβ dist_nonneg hxy s
    rw [Real.dist_eq, hf, ← sub_div, abs_div, abs_of_pos (hξ s), div_le_iff₀ (hξ s)]
    calc |bellman M 1 (fun t ↦ ξ t * x t) s - bellman M 1 (fun t ↦ ξ t * y t) s|
        ≤ β * ξ s * dist x y := h
      _ ≤ β.toNNReal * dist x y * ξ s := by
        have := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal β)
          (mul_nonneg (hξ s).le (dist_nonneg (x := x) (y := y)))
        linarith
  set x₀ : S → ℝ := ContractingWith.fixedPoint (α := S → ℝ) f hcontr
  have hx₀ : f x₀ = x₀ := ContractingWith.fixedPoint_isFixedPt (α := S → ℝ) hcontr
  set V : S → ℝ := fun t ↦ ξ t * x₀ t with hVdef
  have hV : bellman M 1 V = V := funext fun s ↦ by
    have h := congrFun hx₀ s
    simp only [hf] at h
    rw [div_eq_iff (hξ s).ne'] at h
    rw [h, hVdef, mul_comm]
  have hF : ∀ y, weightedMaxNorm ξ (bellman M 1 y - V) ≤ β * weightedMaxNorm ξ (y - V) :=
    fun y ↦ by simpa only [hV] using item1 y V
  refine ⟨V, hV, fun W hW ↦ Contraction.eq_of_apply_eq_of_contraction hξ hβ1 hF hW,
    fun u k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc weightedMaxNorm ξ (bellman M 1 ((bellman M 1)^[k] u) - V)
        ≤ β * weightedMaxNorm ξ ((bellman M 1)^[k] u - V) := hF _
      _ ≤ β * (β ^ k * weightedMaxNorm ξ (u - V)) := mul_le_mul_of_nonneg_left ih hβ0
      _ = β * β ^ k * weightedMaxNorm ξ (u - V) := by ring

end Cslib.Algorithms.Lean.MarkovDecision
