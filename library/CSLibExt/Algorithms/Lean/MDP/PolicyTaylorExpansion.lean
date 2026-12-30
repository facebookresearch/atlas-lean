/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference

/-!
# The Taylor expansion of the value of a policy around another policy

For a finite discounted Markov decision process and two stationary stochastic policies $\pi$ and
$\mu$, the value $V^\pi$ is expanded around $V^\mu$ as a series of terms
$$h_1 = G_\mu\bigl((\pi - \mu) Q^\mu\bigr), \qquad
  h_{k+1} = G_\mu\bigl((\pi - \mu)\, \gamma P h_k\bigr),$$
where $G_\mu$ maps a reward of the states to its value under $\mu$,
$(\pi - \mu) q (x) = \sum_a (\pi(a \mid x) - \mu(a \mid x)) q(x, a)$ and
$(P f)(x, a) = \sum_y P(x, a, y) f(y)$. The term $h_1$ is the first-order term of the local
surrogate of trust-region methods, and the next ones correct it. In the statements the terms are
`taylorTerm`, indexed from `0`, so that `taylorTerm k` is $h_{k+1}$; the remainders
$R_K = V^\pi - V^\mu - \sum_{k \le K} h_k$ are `taylorRemainder`, and the expansions
$Q_K = Q^\mu + \sum_{k \le K} \gamma P h_k$ of the action values are `taylorQValue`.

## Results

* `value_taylor_expansion`: the remainders satisfy $R_{K+1} = G_\mu((\pi - \mu)\, \gamma P R_K)$;
  $h_1$ is the average of the advantage of $\mu$ under $\pi$ along the occupancy of $\mu$;
  $Q^\pi = Q_K + \gamma P R_K$; and $Q_{K+1}$ is the only solution $w$ of
  $w = r + \gamma P^\pi Q_K + \gamma P^\mu (w - Q_K)$, so that $Q_K$ is obtained from $Q^\mu$ by
  $K$ applications of the evaluation operator with off-policy corrections.
* `value_taylor_remainder_le`: if $\sum_a |\pi(a \mid x) - \mu(a \mid x)| \le \varepsilon$ and
  $Q^\mu(x, a) - Q^\mu(x, b) \le \Delta$ for all $x$, $a$ and $b$, then
  $|R_K(x)| \le (\gamma \varepsilon / (1 - \gamma))^K\, \varepsilon \Delta / (2 (1 - \gamma))$ for
  every $K$, with no condition on $\varepsilon$, and the series converges to $V^\pi$ when
  $\gamma \varepsilon < 1 - \gamma$.

## Implementation notes

The policies are `StochasticPolicy` and the values, action values, advantages and occupancies are
`stochValue`, `stochQValue`, `advantage` and `occupancy`; $G_\mu$ is
`mrpValue (policyKernel M μ) …`. The recursion of the remainders comes from
$V^\pi - V^\mu = G_\mu((\pi - \mu) Q^\pi)$ and $Q^\pi - Q^\mu = \gamma P (V^\pi - V^\mu)$. The
bound follows the sizes and the oscillations of the remainders: a combination with weights
$\pi - \mu$, of total $0$ and size at most $\varepsilon$, of numbers within $O$ of each other has
size at most $\varepsilon O / 2$; $G_\mu$ multiplies sizes by at most $1 / (1 - \gamma)$
(`abs_mrpValue_le`); and the first remainder is $G_\pi$ of the averaged advantage
(`stochValue_sub_eq_mrpValue`, the performance difference lemma).

## References

* [Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy Optimization*, ICML 2020 (read: Sections
  2 to 5 and their proofs in the appendix)][tang2020taylor].
* [A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*,
  ALT 2016 (read: Sections 3 and 5)][harutyunyan2016qlambda].
* J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
  Optimization*, ICML 2015 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Filter Topology StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The terms of the expansion of `V^π` around `V^μ`: `taylorTerm 0` is the value under `μ` of
-- `∑ a, (π(a | x) - μ(a | x)) Q^μ(x, a)`, and `taylorTerm (k + 1)` the value under `μ` of
-- `∑ a, (π(a | x) - μ(a | x)) γ ∑ y, P(x, a, y) taylorTerm k y`.
@[nolint docBlame]
noncomputable def taylorTerm (π μ : StochasticPolicy S A) : ℕ → S → ℝ
  | 0 => mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a
  | k + 1 => mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) *
        (γ * ∑ y, M.prob x a y * taylorTerm π μ k y)

-- The remainder after `K` terms: `V^π - V^μ - ∑ k < K, taylorTerm k`.
@[nolint docBlame]
noncomputable def taylorRemainder (π μ : StochasticPolicy S A) (K : ℕ) (x : S) : ℝ :=
  stochValue M γ hM hγ0 hγ1 π x - stochValue M γ hM hγ0 hγ1 μ x -
    ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k x

-- The expansion of the action values with `K` terms:
-- `Q^μ(x, a) + ∑ k < K, γ ∑ y, P(x, a, y) taylorTerm k y`.
@[nolint docBlame]
noncomputable def taylorQValue (π μ : StochasticPolicy S A) (K : ℕ) (x : S) (a : A) : ℝ :=
  stochQValue hM hγ0 hγ1 μ x a +
    ∑ k ∈ range K, γ * ∑ y, M.prob x a y * taylorTerm hM hγ0 hγ1 π μ k y

include hM hγ0 hγ1

variable (π μ : StochasticPolicy S A)

-- Averages of the action values under `μ` are averages of the next states under `P^μ`.
omit hM hγ0 hγ1 [DecidableEq S] in
private theorem sum_policyKernel_mul (f : S → ℝ) (x : S) :
    ∑ y, policyKernel M μ x y * f y = ∑ a, μ.prob x a * ∑ y, M.prob x a y * f y := by
  simp only [policyKernel, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by ring

-- `V^π - V^μ` is the value under `μ` of `∑ a, (π(a | x) - μ(a | x)) Q^π(x, a)`.
private theorem stochValue_sub_eq :
    stochValue M γ hM hγ0 hγ1 π - stochValue M γ hM hγ0 hγ1 μ =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 π x a := by
  refine eq_mrpValue _ hγ0 hγ1 fun x => ?_
  have h1 := stochValue_eq hM hγ0 hγ1 π x
  have h2 := stochValue_eq hM hγ0 hγ1 μ x
  have h3 := sum_prob_mul_qValue (M := M) (γ := γ) μ (stochValue M γ hM hγ0 hγ1 π) x
  have h4 := sum_prob_mul_qValue (M := M) (γ := γ) μ (stochValue M γ hM hγ0 hγ1 μ) x
  simp only [Pi.sub_apply, stochQValue, sub_mul, sum_sub_distrib, mul_sub]
  rw [h1, h2]
  rw [h3] at ⊢
  rw [h4]
  ring

-- `Q^π - Q^μ = γ P (V^π - V^μ)`.
private theorem stochQValue_sub (x : S) (a : A) :
    stochQValue hM hγ0 hγ1 π x a - stochQValue hM hγ0 hγ1 μ x a =
      γ * ∑ y, M.prob x a y * (stochValue M γ hM hγ0 hγ1 π y - stochValue M γ hM hγ0 hγ1 μ y) := by
  simp only [stochQValue, qValue, mul_sub, sum_sub_distrib]
  ring

-- The correction operator `f ↦ G_μ(∑ a, (π - μ) γ P f)`.
private noncomputable def corr (f : S → ℝ) : S → ℝ :=
  mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
    fun x => ∑ a, (π.prob x a - μ.prob x a) * (γ * ∑ y, M.prob x a y * f y)

-- The correction operator is additive.
private theorem corr_add (f g : S → ℝ) :
    corr hM hγ0 hγ1 π μ f + corr hM hγ0 hγ1 π μ g = corr hM hγ0 hγ1 π μ (f + g) := by
  unfold corr
  rw [← mrpValue_add]
  congr 1
  funext x
  simp only [Pi.add_apply, mul_add, sum_add_distrib]

-- Each term after the first is the correction of the previous one.
private theorem taylorTerm_succ (k : ℕ) :
    taylorTerm hM hγ0 hγ1 π μ (k + 1) = corr hM hγ0 hγ1 π μ (taylorTerm hM hγ0 hγ1 π μ k) := rfl

-- `R_K = h_{K+1} + T R_K` for every `K`.
private theorem taylorRemainder_eq (K : ℕ) :
    taylorRemainder hM hγ0 hγ1 π μ K =
      taylorTerm hM hγ0 hγ1 π μ K + corr hM hγ0 hγ1 π μ (taylorRemainder hM hγ0 hγ1 π μ K) := by
  induction K with
  | zero =>
    have h0 : taylorRemainder hM hγ0 hγ1 π μ 0 =
        stochValue M γ hM hγ0 hγ1 π - stochValue M γ hM hγ0 hγ1 μ := by
      funext x
      simp [taylorRemainder]
    rw [h0]
    conv_lhs => rw [stochValue_sub_eq]
    rw [taylorTerm, corr, ← mrpValue_add]
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have := stochQValue_sub hM hγ0 hγ1 π μ x a
    rw [← this]
    ring
  | succ K ih =>
    have hR : taylorRemainder hM hγ0 hγ1 π μ (K + 1) =
        taylorRemainder hM hγ0 hγ1 π μ K - taylorTerm hM hγ0 hγ1 π μ K := by
      funext x
      simp only [taylorRemainder, sum_range_succ, Pi.sub_apply]
      ring
    have hT : taylorRemainder hM hγ0 hγ1 π μ (K + 1) =
        corr hM hγ0 hγ1 π μ (taylorRemainder hM hγ0 hγ1 π μ K) := by
      rw [hR]
      nth_rewrite 1 [ih]
      simp
    rw [taylorTerm_succ, corr_add]
    conv_rhs => rw [show taylorTerm hM hγ0 hγ1 π μ K + taylorRemainder hM hγ0 hγ1 π μ (K + 1) =
      taylorRemainder hM hγ0 hγ1 π μ K by rw [hR]; abel]
    exact hT

-- `∑ a, (π - μ) Q^μ = ∑ a, π A^μ`.
private theorem sum_sub_mul_stochQValue (x : S) :
    ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a =
      ∑ a, π.prob x a * advantage hM hγ0 hγ1 μ x a := by
  have h : ∑ a, μ.prob x a * stochQValue hM hγ0 hγ1 μ x a = stochValue M γ hM hγ0 hγ1 μ x :=
    (stochValue_eq hM hγ0 hγ1 μ x).symm
  simp only [advantage, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, π.sum_prob, one_mul, h]

-- The first term, as a sum weighted by the occupancy of `μ`.
private theorem taylorTerm_zero (x₀ : S) :
    taylorTerm hM hγ0 hγ1 π μ 0 x₀ = (1 - γ)⁻¹ * ∑ x, occupancy hM hγ0 hγ1 μ x₀ x *
      ∑ a, π.prob x a * advantage hM hγ0 hγ1 μ x a := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  simp only [taylorTerm]
  simp_rw [sum_sub_mul_stochQValue hM hγ0 hγ1 π μ]
  unfold occupancy
  rw [sum_visitation_mul, inv_mul_cancel_left₀ h1]

-- `γ ∑ y, P(x, a, y) ∑ k, f k y = ∑ k, γ ∑ y, P(x, a, y) f k y`.
omit hM hγ0 hγ1 [DecidableEq S] [Fintype A] in
private theorem mul_sum_prob_sum (f : ℕ → S → ℝ) (K : ℕ) (x : S) (a : A) :
    γ * ∑ y, M.prob x a y * ∑ k ∈ range K, f k y =
      ∑ k ∈ range K, γ * ∑ y, M.prob x a y * f k y := by
  simp only [mul_sum]
  exact sum_comm

-- `Q_K = Q^μ + γ P (∑ k < K, taylorTerm k)`.
private theorem taylorQValue_eq (K : ℕ) (x : S) (a : A) :
    taylorQValue hM hγ0 hγ1 π μ K x a = stochQValue hM hγ0 hγ1 μ x a +
      γ * ∑ y, M.prob x a y * ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k y := by
  rw [taylorQValue, mul_sum_prob_sum]

-- The action values: `Q^π = Q_K + γ P R_K`.
private theorem stochQValue_eq_taylorQValue (K : ℕ) (x : S) (a : A) :
    stochQValue hM hγ0 hγ1 π x a = taylorQValue hM hγ0 hγ1 π μ K x a +
      γ * ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y := by
  have h := stochQValue_sub hM hγ0 hγ1 π μ x a
  have e : ∀ y, stochValue M γ hM hγ0 hγ1 π y - stochValue M γ hM hγ0 hγ1 μ y =
      ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k y + taylorRemainder hM hγ0 hγ1 π μ K y :=
    fun y => by simp only [taylorRemainder]; ring
  simp only [e, mul_add, sum_add_distrib] at h
  rw [taylorQValue_eq]
  linarith

-- Each term is its own first step plus `γ P^μ` of itself.
private theorem taylorTerm_eq (k : ℕ) (y : S) :
    taylorTerm hM hγ0 hγ1 π μ k y = (match k with
      | 0 => ∑ a, (π.prob y a - μ.prob y a) * stochQValue hM hγ0 hγ1 μ y a
      | k + 1 => ∑ a, (π.prob y a - μ.prob y a) *
          (γ * ∑ z, M.prob y a z * taylorTerm hM hγ0 hγ1 π μ k z)) +
      γ * ∑ z, policyKernel M μ y z * taylorTerm hM hγ0 hγ1 π μ k z := by
  cases k with
  | zero => exact mrpValue_eq _ hγ0 hγ1 _ y
  | succ k => exact mrpValue_eq _ hγ0 hγ1 _ y

-- The sum of the first `K + 1` terms.
private theorem sum_taylorTerm (K : ℕ) (y : S) :
    ∑ k ∈ range (K + 1), taylorTerm hM hγ0 hγ1 π μ k y =
      ∑ a, (π.prob y a - μ.prob y a) * stochQValue hM hγ0 hγ1 μ y a +
      ∑ a, (π.prob y a - μ.prob y a) *
        (γ * ∑ z, M.prob y a z * ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k z) +
      γ * ∑ z, policyKernel M μ y z * ∑ k ∈ range (K + 1), taylorTerm hM hγ0 hγ1 π μ k z := by
  rw [sum_congr rfl fun k _ => taylorTerm_eq hM hγ0 hγ1 π μ k y, sum_add_distrib,
    sum_range_succ']
  have hA : ∑ k ∈ range K, ∑ a, (π.prob y a - μ.prob y a) *
      (γ * ∑ z, M.prob y a z * taylorTerm hM hγ0 hγ1 π μ k z) =
      ∑ a, (π.prob y a - μ.prob y a) *
        (γ * ∑ z, M.prob y a z * ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k z) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum_prob_sum, mul_sum]
  have hB : ∑ k ∈ range (K + 1), γ * ∑ z, policyKernel M μ y z * taylorTerm hM hγ0 hγ1 π μ k z =
      γ * ∑ z, policyKernel M μ y z * ∑ k ∈ range (K + 1), taylorTerm hM hγ0 hγ1 π μ k z := by
    simp only [mul_sum]
    exact sum_comm
  rw [hA, hB]
  ring

-- The equation of the operator for `Q_{K+1}`.
private theorem taylorQValue_succ (K : ℕ) (x : S) (a : A) :
    taylorQValue hM hγ0 hγ1 π μ (K + 1) x a = M.reward x a + γ * ∑ y, M.prob x a y *
      (∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
        ∑ b, μ.prob y b * (taylorQValue hM hγ0 hγ1 π μ (K + 1) y b -
          taylorQValue hM hγ0 hγ1 π μ K y b)) := by
  set H : ℕ → S → ℝ := fun K z => ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k z with hH
  set W : ℕ → S → A → ℝ := fun K y b => ∑ z, M.prob y b z * H K z with hW
  have hQ : ∀ K y b, taylorQValue hM hγ0 hγ1 π μ K y b =
      stochQValue hM hγ0 hγ1 μ y b + γ * W K y b := fun K y b =>
    taylorQValue_eq hM hγ0 hγ1 π μ K y b
  -- the bracket is `V^μ + H_{K+1}`
  have hy : ∀ y, ∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
      ∑ b, μ.prob y b * (taylorQValue hM hγ0 hγ1 π μ (K + 1) y b -
        taylorQValue hM hγ0 hγ1 π μ K y b) =
      stochValue M γ hM hγ0 hγ1 μ y + H (K + 1) y := by
    intro y
    have hV : ∑ b, μ.prob y b * stochQValue hM hγ0 hγ1 μ y b = stochValue M γ hM hγ0 hγ1 μ y :=
      (stochValue_eq hM hγ0 hγ1 μ y).symm
    have hS := sum_taylorTerm hM hγ0 hγ1 π μ K y
    rw [sum_policyKernel_mul] at hS
    calc ∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
          ∑ b, μ.prob y b * (taylorQValue hM hγ0 hγ1 π μ (K + 1) y b -
            taylorQValue hM hγ0 hγ1 π μ K y b)
        = ∑ b, (π.prob y b * (stochQValue hM hγ0 hγ1 μ y b + γ * W K y b) +
            μ.prob y b * (γ * W (K + 1) y b - γ * W K y b)) := by
          rw [sum_add_distrib]
          simp only [hQ]
          congr 1
          refine sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ b, (μ.prob y b * stochQValue hM hγ0 hγ1 μ y b +
            (π.prob y b - μ.prob y b) * stochQValue hM hγ0 hγ1 μ y b +
            (π.prob y b - μ.prob y b) * (γ * W K y b) + γ * (μ.prob y b * W (K + 1) y b)) :=
          sum_congr rfl fun b _ => by ring
      _ = stochValue M γ hM hγ0 hγ1 μ y + H (K + 1) y := by
          simp only [sum_add_distrib, hV, ← mul_sum]
          rw [show H (K + 1) y = ∑ k ∈ range (K + 1), taylorTerm hM hγ0 hγ1 π μ k y from rfl, hS]
          ring
  rw [hQ, stochQValue, qValue]
  simp only [hy, mul_add, sum_add_distrib]
  ring

-- The equation of the operator has only one solution.
private theorem eq_of_operator (K : ℕ) {w : S → A → ℝ}
    (hw : ∀ x a, w x a = M.reward x a + γ * ∑ y, M.prob x a y *
      (∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
        ∑ b, μ.prob y b * (w y b - taylorQValue hM hγ0 hγ1 π μ K y b))) :
    w = taylorQValue hM hγ0 hγ1 π μ (K + 1) := by
  have hQ := taylorQValue_succ hM hγ0 hγ1 π μ K
  -- the difference `e = w - Q` solves `e = γ P μ e`
  have hex : ∀ x a, w x a - taylorQValue hM hγ0 hγ1 π μ (K + 1) x a = γ * ∑ y, M.prob x a y *
      ∑ b, μ.prob y b * (w y b - taylorQValue hM hγ0 hγ1 π μ (K + 1) y b) := by
    intro x a
    rw [hw, hQ]
    simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib]
    ring
  have hf0 : (fun y => ∑ b, μ.prob y b * (w y b - taylorQValue hM hγ0 hγ1 π μ (K + 1) y b)) =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1 fun _ => 0 := by
    refine eq_mrpValue _ hγ0 hγ1 fun x => ?_
    rw [sum_policyKernel_mul, zero_add, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hex]
    ring
  rw [mrpValue_const, zero_div] at hf0
  have h0 : ∀ y, ∑ b, μ.prob y b * (w y b - taylorQValue hM hγ0 hγ1 π μ (K + 1) y b) = 0 :=
    fun y => congrFun hf0 y
  funext x a
  have := hex x a
  simp only [h0, mul_zero, sum_const_zero] at this
  linarith

/-- **The value of a policy is the value of another policy plus a series of corrections, with an
exact recursion for the remainder.** Let $M$ be a Markov decision process with a
finite set of states $S$, a finite set of actions $A$, real rewards $r(x, a)$ and transition
probabilities $P(x, a, y)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$,
and let $\pi$ and $\mu$ be stochastic policies, with values $V^\pi$, $V^\mu$ and action values
$Q^\pi(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) V^\pi(y)$ and $Q^\mu$. For a function $g$ of
the states write $G_\mu g$ for its value under $\mu$, the solution $v$ of
$v(x) = g(x) + \gamma \sum_a \mu(a \mid x) \sum_y P(x, a, y) v(y)$, and for a function $q$ of
the pairs write $(\pi - \mu) q (x) = \sum_a (\pi(a \mid x) - \mu(a \mid x)) q(x, a)$ and
$(P f)(x, a) = \sum_y P(x, a, y) f(y)$ for a function $f$ of the states. The terms of the
expansion of $V^\pi$ around $V^\mu$ are the functions of the states
$$h_1 = G_\mu\bigl((\pi - \mu) Q^\mu\bigr), \qquad
  h_{k+1} = G_\mu\bigl((\pi - \mu)\, \gamma P h_k\bigr),$$
the remainders are $R_K = V^\pi - V^\mu - \sum_{k=1}^{K} h_k$, and the expansion of the action
values is $Q_K = Q^\mu + \sum_{k=1}^{K} \gamma P h_k$. Then for every $K \ge 0$:

1. $R_0 = V^\pi - V^\mu$ and $R_{K+1} = G_\mu((\pi - \mu)\, \gamma P R_K)$;
2. $h_1(x_0) = (1 - \gamma)^{-1} \sum_x d^\mu_{x_0}(x) \sum_a \pi(a \mid x) A^\mu(x, a)$ for every
   state $x_0$, where $d^\mu_{x_0}$ is the normalized discounted occupancy of $\mu$ from $x_0$ and
   $A^\mu = Q^\mu - V^\mu$ the advantage of $\mu$: the first-order term of the surrogate objective;
3. $Q^\pi = Q_K + \gamma P R_K$;
4. $Q_{K+1}(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) \bigl(\sum_b \pi(b \mid y) Q_K(y, b) +
   \sum_b \mu(b \mid y) (Q_{K+1}(y, b) - Q_K(y, b))\bigr)$ for all $x$ and $a$;
5. every function $w$ of the pairs that satisfies the equation of item 4 in place of $Q_{K+1}$ is
   $Q_{K+1}$.

By items 4 and 5, and $Q_0 = Q^\mu$, the expansion $Q_K$ is obtained from $Q^\mu$ by $K$
applications of the operator that maps $q$ to the solution $w$ of
$w = r + \gamma P^\pi q + \gamma P^\mu (w - q)$, where $P^\pi q(x, a) = \sum_y P(x, a, y) \sum_b
\pi(b \mid y) q(y, b)$: the evaluation of $\pi$ with off-policy corrections and full traces from
data of $\mu$.

Source: [Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy Optimization*, ICML 2020 (read:
Sections 2 to 5 and their proofs in the appendix)][tang2020taylor], who give the expansion of
$Q^\pi$ around $Q^\mu$, its first-order term as the surrogate objective of trust-region methods, and
its relation with the evaluation operator with off-policy corrections, the operator of [A.
Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*, ALT
2016 (read: Sections 3 and 5)][harutyunyan2016qlambda]. Derived here: the exact recursion of the
remainders on the states in item 1, and the proofs. -/
theorem value_taylor_expansion :
    (∀ K, taylorRemainder hM hγ0 hγ1 π μ (K + 1) =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1 fun x =>
        ∑ a, (π.prob x a - μ.prob x a) *
          (γ * ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y)) ∧
    (∀ x₀, taylorTerm hM hγ0 hγ1 π μ 0 x₀ = (1 - γ)⁻¹ * ∑ x, occupancy hM hγ0 hγ1 μ x₀ x *
      ∑ a, π.prob x a * advantage hM hγ0 hγ1 μ x a) ∧
    (∀ K x a, stochQValue hM hγ0 hγ1 π x a = taylorQValue hM hγ0 hγ1 π μ K x a +
      γ * ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y) ∧
    (∀ K x a, taylorQValue hM hγ0 hγ1 π μ (K + 1) x a = M.reward x a + γ * ∑ y, M.prob x a y *
      (∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
        ∑ b, μ.prob y b * (taylorQValue hM hγ0 hγ1 π μ (K + 1) y b -
          taylorQValue hM hγ0 hγ1 π μ K y b))) ∧
    ∀ K (w : S → A → ℝ), (∀ x a, w x a = M.reward x a + γ * ∑ y, M.prob x a y *
      (∑ b, π.prob y b * taylorQValue hM hγ0 hγ1 π μ K y b +
        ∑ b, μ.prob y b * (w y b - taylorQValue hM hγ0 hγ1 π μ K y b))) →
      w = taylorQValue hM hγ0 hγ1 π μ (K + 1) := by
  refine ⟨fun K => ?_, taylorTerm_zero hM hγ0 hγ1 π μ,
    stochQValue_eq_taylorQValue hM hγ0 hγ1 π μ, taylorQValue_succ hM hγ0 hγ1 π μ,
    fun K w hw => eq_of_operator hM hγ0 hγ1 π μ K hw⟩
  have h := taylorRemainder_eq hM hγ0 hγ1 π μ K
  have hR : taylorRemainder hM hγ0 hγ1 π μ (K + 1) =
      taylorRemainder hM hγ0 hγ1 π μ K - taylorTerm hM hγ0 hγ1 π μ K := by
    funext x
    simp only [taylorRemainder, sum_range_succ, Pi.sub_apply]
    ring
  rw [hR]
  nth_rewrite 1 [h]
  simp only [add_sub_cancel_left]
  rfl

omit hM hγ0 hγ1 [DecidableEq S] [Fintype S] in
-- A combination with weights of total `0` and total size at most `ε` of numbers that differ by at
-- most `O` has size at most `ε O / 2`.
private theorem abs_sum_mul_le [Nonempty A] {d g : A → ℝ} {ε O : ℝ} (hd : ∑ a, d a = 0)
    (hε : ∑ a, |d a| ≤ ε) (hg : ∀ a b, g a - g b ≤ O) : |∑ a, d a * g a| ≤ ε * O / 2 := by
  obtain ⟨a₁, -, h₁⟩ := exists_max_image univ g univ_nonempty
  obtain ⟨a₂, -, h₂⟩ := exists_min_image univ g univ_nonempty
  set c := (g a₁ + g a₂) / 2 with hc
  have e : ∑ a, d a * g a = ∑ a, d a * (g a - c) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  have hgc : ∀ a, |g a - c| ≤ (g a₁ - g a₂) / 2 := fun a => by
    rw [abs_le]
    constructor <;> linarith [h₁ a (mem_univ a), h₂ a (mem_univ a), hc]
  have hε0 : 0 ≤ ε := (sum_nonneg fun a _ => abs_nonneg (d a)).trans hε
  have hO : g a₁ - g a₂ ≤ O := hg a₁ a₂
  rw [e]
  calc |∑ a, d a * (g a - c)| ≤ ∑ a, |d a| * ((g a₁ - g a₂) / 2) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hgc a) (abs_nonneg _))
    _ = (∑ a, |d a|) * ((g a₁ - g a₂) / 2) := by rw [sum_mul]
    _ ≤ ε * ((g a₁ - g a₂) / 2) :=
        mul_le_mul_of_nonneg_right hε (by linarith [h₂ a₁ (mem_univ a₁)])
    _ ≤ ε * O / 2 := by nlinarith

omit hγ0 hγ1 [DecidableEq S] [Fintype A] in
-- Two averages of numbers that differ by at most `O` differ by at most `O`.
private theorem sum_prob_sub_le (x : S) (a b : A) {f : S → ℝ} {O : ℝ}
    (hf : ∀ y z, f y - f z ≤ O) :
    ∑ y, M.prob x a y * f y - ∑ z, M.prob x b z * f z ≤ O := by
  have h1 : ∑ y, M.prob x a y = 1 := hM.2 x a
  have h2 : ∑ z, M.prob x b z = 1 := hM.2 x b
  have e : ∑ y, M.prob x a y * f y - ∑ z, M.prob x b z * f z =
      ∑ y, ∑ z, M.prob x a y * M.prob x b z * (f y - f z) := by
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, ← mul_sum, h2]
      ring
    · rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul, ← sum_mul, h1]
      ring
  rw [e]
  calc ∑ y, ∑ z, M.prob x a y * M.prob x b z * (f y - f z)
      ≤ ∑ y, ∑ z, M.prob x a y * M.prob x b z * O :=
        sum_le_sum fun y _ => sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hf y z) (mul_nonneg (hM.1 x a y) (hM.1 x b z))
    _ = O := by
        simp only [← sum_mul, ← mul_sum, h2, h1]
        ring

-- The sizes and the oscillations of the remainders.
private theorem taylorRemainder_bounds {ε Δ : ℝ}
    (hε : ∀ x, ∑ a, |π.prob x a - μ.prob x a| ≤ ε)
    (hΔ : ∀ x a b, stochQValue hM hγ0 hγ1 μ x a - stochQValue hM hγ0 hγ1 μ x b ≤ Δ) (K : ℕ) :
    (∀ x, |taylorRemainder hM hγ0 hγ1 π μ K x| ≤
      (γ * ε / (1 - γ)) ^ K * (ε * Δ / (1 - γ)) / 2) ∧
    ∀ x y, taylorRemainder hM hγ0 hγ1 π μ K x - taylorRemainder hM hγ0 hγ1 π μ K y ≤
      (γ * ε / (1 - γ)) ^ K * (ε * Δ / (1 - γ)) := by
  have h1 : 0 < 1 - γ := by linarith
  have hd : ∀ x, ∑ a, (π.prob x a - μ.prob x a) = 0 := fun x => by
    rw [sum_sub_distrib, π.sum_prob, μ.sum_prob, sub_self]
  -- the bound on the size gives the bound on the oscillation
  have hosc : ∀ (f : S → ℝ) (C : ℝ), (∀ x, |f x| ≤ C / 2) → ∀ x y, f x - f y ≤ C :=
    fun f C hf x y => by linarith [(abs_le.1 (hf x)).2, (abs_le.1 (hf y)).1]
  induction K with
  | zero =>
    have hsize : ∀ x, |taylorRemainder hM hγ0 hγ1 π μ 0 x| ≤
        (γ * ε / (1 - γ)) ^ 0 * (ε * Δ / (1 - γ)) / 2 := by
      intro x
      have h := congrFun (stochValue_sub_eq_mrpValue hM hγ0 hγ1 μ π) x
      have e : taylorRemainder hM hγ0 hγ1 π μ 0 x =
          stochValue M γ hM hγ0 hγ1 π x - stochValue M γ hM hγ0 hγ1 μ x := by
        simp [taylorRemainder]
      rw [e, ← Pi.sub_apply, h]
      have hc : ∀ x, |∑ a, π.prob x a * advantage hM hγ0 hγ1 μ x a| ≤ ε * Δ / 2 := fun x => by
        have : Nonempty A := (π x).nonempty
        rw [← sum_sub_mul_stochQValue hM hγ0 hγ1 π μ]
        exact abs_sum_mul_le (hd x) (hε x) (hΔ x)
      refine (abs_mrpValue_le _ hγ0 hγ1 hc x).trans (le_of_eq ?_)
      field_simp
    exact ⟨hsize, hosc _ _ hsize⟩
  | succ K ih =>
    have hsize : ∀ x, |taylorRemainder hM hγ0 hγ1 π μ (K + 1) x| ≤
        (γ * ε / (1 - γ)) ^ (K + 1) * (ε * Δ / (1 - γ)) / 2 := by
      intro x
      rw [(value_taylor_expansion hM hγ0 hγ1 π μ).1 K]
      set B := (γ * ε / (1 - γ)) ^ K * (ε * Δ / (1 - γ))
      have hc : ∀ x, |∑ a, (π.prob x a - μ.prob x a) *
          (γ * ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y)| ≤ γ * (ε * B / 2) :=
        fun x => by
          have : Nonempty A := (π x).nonempty
          have h := abs_sum_mul_le (d := fun a => π.prob x a - μ.prob x a)
            (g := fun a => ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y) (O := B)
            (hd x) (hε x) fun a b => sum_prob_sub_le hM x a b ih.2
          have e : ∑ a, (π.prob x a - μ.prob x a) *
              (γ * ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y) =
              γ * ∑ a, (π.prob x a - μ.prob x a) *
                ∑ y, M.prob x a y * taylorRemainder hM hγ0 hγ1 π μ K y := by
            rw [mul_sum]
            exact sum_congr rfl fun a _ => by ring
          rw [e, abs_mul, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left h hγ0
      refine (abs_mrpValue_le _ hγ0 hγ1 hc x).trans (le_of_eq ?_)
      simp only [B, pow_succ]
      field_simp
    exact ⟨hsize, hosc _ _ hsize⟩

/-- **The remainder of the expansion with $K$ terms is at most a geometric bound, with no
condition on the distance of the policies.** Let $M$ be a Markov decision process with a
finite set of states $S$, a finite set of actions $A$, real rewards $r(x, a)$ and transition
probabilities $P(x, a, y)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$,
and let $\pi$ and $\mu$ be stochastic policies, with values $V^\pi$, $V^\mu$ and action values
$Q^\pi(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) V^\pi(y)$ and $Q^\mu$. For a function $g$ of
the states write $G_\mu g$ for its value under $\mu$, the solution $v$ of
$v(x) = g(x) + \gamma \sum_a \mu(a \mid x) \sum_y P(x, a, y) v(y)$, and for a function $q$ of
the pairs write $(\pi - \mu) q (x) = \sum_a (\pi(a \mid x) - \mu(a \mid x)) q(x, a)$ and
$(P f)(x, a) = \sum_y P(x, a, y) f(y)$ for a function $f$ of the states. The terms of the
expansion of $V^\pi$ around $V^\mu$ are the functions of the states
$$h_1 = G_\mu\bigl((\pi - \mu) Q^\mu\bigr), \qquad
  h_{k+1} = G_\mu\bigl((\pi - \mu)\, \gamma P h_k\bigr),$$
the remainders are $R_K = V^\pi - V^\mu - \sum_{k=1}^{K} h_k$, and the expansion of the action
values is $Q_K = Q^\mu + \sum_{k=1}^{K} \gamma P h_k$. Let
$\varepsilon, \Delta \in \mathbb{R}$ with $\sum_a |\pi(a \mid x) - \mu(a \mid x)| \le \varepsilon$
and $Q^\mu(x, a) - Q^\mu(x, b) \le \Delta$ for all states $x$ and actions $a$ and $b$. Then:

1. for every $K \ge 0$ and every state $x$,
   $$\Bigl|V^\pi(x) - V^\mu(x) - \sum_{k=1}^{K} h_k(x)\Bigr| \le
     \Bigl(\frac{\gamma \varepsilon}{1 - \gamma}\Bigr)^K
     \frac{\varepsilon \Delta}{2 (1 - \gamma)};$$
2. if $\gamma \varepsilon < 1 - \gamma$, then $V^\mu(x) + \sum_{k=1}^{K} h_k(x) \to V^\pi(x)$ as
   $K \to \infty$, for every state $x$.

For $K = 1$ the bound is $\gamma \varepsilon^2 \Delta / (2 (1 - \gamma)^2)$: the first-order
(surrogate) objective has an error that is quadratic in $\varepsilon$. With
$\alpha = \varepsilon/2$, the largest total variation distance between $\pi(\cdot \mid x)$ and
$\mu(\cdot \mid x)$ when $\varepsilon$ is the smallest possible, and $\Delta \le 2 \max |A^\mu|$ for
the advantage $A^\mu = Q^\mu - V^\mu$, it is at most
$4 \gamma \alpha^2 \max |A^\mu| / (1 - \gamma)^2$.

Source: [Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy Optimization*, ICML 2020 (read:
Sections 2 to 5 and their proofs in the appendix)][tang2020taylor], who bound the error of the
expansion with $K$ terms when $\varepsilon < (1 - \gamma) / \gamma$, by a bound with the maximal
size of the rewards in place of $\Delta$ and an additional factor
$(1 - \gamma \varepsilon / (1 - \gamma))^{-1}$. For $K = 1$ the bound with $\max |A^\mu|$, for the
lower side of the error, is the policy improvement bound of J. Schulman, S. Levine, P. Moritz, M. I.
Jordan and P. Abbeel, *Trust Region Policy Optimization*, ICML 2015 (not read; unverified). Derived
here: the bound for every $K$ and every $\varepsilon$, without that factor and with $\Delta$, the
convergence in item 2 from it, and the proofs. -/
theorem value_taylor_remainder_le {ε Δ : ℝ} (hε : ∀ x, ∑ a, |π.prob x a - μ.prob x a| ≤ ε)
    (hΔ : ∀ x a b, stochQValue hM hγ0 hγ1 μ x a - stochQValue hM hγ0 hγ1 μ x b ≤ Δ) :
    (∀ K x, |taylorRemainder hM hγ0 hγ1 π μ K x| ≤
      (γ * ε / (1 - γ)) ^ K * (ε * Δ / (2 * (1 - γ)))) ∧
    (γ * ε < 1 - γ → ∀ x, Tendsto (fun K => stochValue M γ hM hγ0 hγ1 μ x +
      ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k x) atTop (𝓝 (stochValue M γ hM hγ0 hγ1 π x))) := by
  have h1 : 0 < 1 - γ := by linarith
  have hb : ∀ K x, |taylorRemainder hM hγ0 hγ1 π μ K x| ≤
      (γ * ε / (1 - γ)) ^ K * (ε * Δ / (2 * (1 - γ))) := fun K x => by
    refine ((taylorRemainder_bounds hM hγ0 hγ1 π μ hε hΔ K).1 x).trans (le_of_eq ?_)
    field_simp
  refine ⟨hb, fun hlt x => ?_⟩
  have hε0 : 0 ≤ ε := (sum_nonneg fun a _ => abs_nonneg _).trans (hε x)
  have hρ0 : 0 ≤ γ * ε / (1 - γ) := div_nonneg (mul_nonneg hγ0 hε0) h1.le
  have hρ1 : γ * ε / (1 - γ) < 1 := (div_lt_one h1).2 hlt
  have hR : Tendsto (fun K => taylorRemainder hM hγ0 hγ1 π μ K x) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
      (ε * Δ / (2 * (1 - γ)))
    rw [zero_mul] at hp
    exact squeeze_zero_norm (fun K => hb K x) hp
  have e : ∀ K, stochValue M γ hM hγ0 hγ1 μ x + ∑ k ∈ range K, taylorTerm hM hγ0 hγ1 π μ k x =
      stochValue M γ hM hγ0 hγ1 π x - taylorRemainder hM hγ0 hγ1 π μ K x := fun K => by
    simp only [taylorRemainder]
    ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := stochValue M γ hM hγ0 hγ1 π x)).sub hR

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
