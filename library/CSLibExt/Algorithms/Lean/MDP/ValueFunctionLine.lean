/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OneStatePolicyChange
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

/-!
# Values of mixtures of two policies that differ in one state fill a segment

Let $M$ be a Markov decision process with finitely many states and actions and stochastic
transition probabilities, let $0 \le \gamma < 1$ be a discount factor, and write $V^\pi$ for the
discounted value of a stationary stochastic policy $\pi$. Let $\pi_0$ and $\pi_1$ be stationary
stochastic policies that agree in every state other than a state $s$. The state-wise mixtures
$(1 - \alpha) \pi_0 + \alpha \pi_1$ for $0 \le \alpha \le 1$ have values
$V^{\pi_0} + c(\alpha) (V^{\pi_1} - V^{\pi_0})$ for a function $c$ that is continuous and
strictly increasing on $[0, 1]$ with $c(0) = 0$ and $c(1) = 1$
(`exists_stochValue_mix_eq_add_smul`). These values are therefore exactly the points of the
segment from $V^{\pi_0}$ to $V^{\pi_1}$ (`range_stochValue_mix`).

Both results are derived from the line theorem `stochValue_sub_eq_div_mul_visits` of
`library/CSLibExt/Algorithms/Lean/MDP/OneStatePolicyChange.lean`, whose
`image_stochValue_eq_segment` describes the values of all policies that agree with $\pi_0$
outside $s$.

## Main results

* `exists_stochValue_mix_eq_add_smul`: the values of the mixtures, parametrized monotonically.
* `range_stochValue_mix`: the values of the mixtures form the segment.
-/

public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

/-- **Values of mixtures of policies that differ in one state.** Let $M$ be a Markov decision
process with finitely many states and actions and stochastic transition probabilities, let
$0 \le \gamma < 1$, write $V^\pi$ for the discounted value of a stationary stochastic policy
$\pi$, and let $\pi_0$ and $\pi_1$ be stationary stochastic policies that agree in every state
other than a state $s$. There is a function $c$ on the reals, continuous and strictly increasing
on $[0, 1]$ with $c(0) = 0$ and $c(1) = 1$, such that for every $0 \le \alpha \le 1$ the
state-wise mixture $(1 - \alpha) \pi_0 + \alpha \pi_1$ has value
$V^{\pi_0} + c(\alpha) (V^{\pi_1} - V^{\pi_0})$.

Source: derived here from `stochValue_sub_eq_div_mul_visits`. -/
theorem exists_stochValue_mix_eq_add_smul (π₀ π₁ : StochasticPolicy S A) {s : S}
    (h : ∀ x ≠ s, π₁ x = π₀ x) :
    ∃ c : ℝ → ℝ, c 0 = 0 ∧ c 1 = 1 ∧ StrictMonoOn c (Set.Icc 0 1) ∧
      ContinuousOn c (Set.Icc 0 1) ∧ ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
        stochValue M γ hM hγ0 hγ1 (mix α hα0 hα1 π₀ π₁) = stochValue M γ hM hγ0 hγ1 π₀ +
          c α • (stochValue M γ hM hγ0 hγ1 π₁ - stochValue M γ hM hγ0 hγ1 π₀) := by
  -- outside `s`, the two policies have the same action probabilities
  have hprob : ∀ x, x ≠ s → ∀ a, π₁.prob x a = π₀.prob x a := fun x hx a => by
    simp only [StochasticPolicy.prob, h x hx]
  obtain ⟨⟨-, -, hg⟩, hline, -⟩ := stochValue_sub_eq_div_mul_visits hM hγ0 hγ1 π₀ s
  obtain ⟨hD₁, hV₁⟩ := hline π₁ hprob
  set V₀ := stochValue M γ hM hγ0 hγ1 π₀
  set g := mrpValue (policyKernel M π₀) (policyKernel_mem hM π₀) hγ0 hγ1 (Pi.single s 1)
  -- the averaged advantage of `π₁` at `s` and the denominator of the line theorem
  set B := ∑ a, π₁.prob s a * qValue M γ V₀ s a - V₀ s with hB
  set D₁ := g s - γ * ∑ a, π₁.prob s a * ∑ s', M.prob s a s' * g s' with hD₁def
  set κ := 1 - D₁ with hκ
  have hκ1 : κ < 1 := by linarith
  have hκ' : 1 - κ ≠ 0 := by linarith
  -- the denominator `1 - α κ` is positive on `[0, 1]`
  have hden : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → 0 < 1 - α * κ := by
    intro α hα0 hα1
    rcases eq_or_lt_of_le hα0 with rfl | hpos
    · simp
    · nlinarith [mul_lt_mul_of_pos_left hκ1 hpos]
  -- the denominator of the line theorem is `1` for `π₀` itself
  have hD₀ : g s - γ * ∑ a, π₀.prob s a * ∑ s', M.prob s a s' * g s' = 1 := by
    have hs := hg s
    rw [Pi.single_eq_same] at hs
    have hk : ∑ s', policyKernel M π₀ s s' * g s' =
        ∑ a, π₀.prob s a * ∑ s', M.prob s a s' * g s' := by
      simp only [policyKernel, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun s' _ => by ring
    rw [hk] at hs
    linarith
  -- the advantage of `π₀` at `s` averages to zero under `π₀`
  have hQ₀ : ∑ a, π₀.prob s a * qValue M γ V₀ s a = V₀ s := (stochValue_eq hM hγ0 hγ1 π₀ s).symm
  refine ⟨fun α => α * (1 - κ) / (1 - α * κ), by simp, by simp [hκ'], ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only
    rw [div_lt_div_iff₀ (hden a ha.1 ha.2) (hden b hb.1 hb.2)]
    nlinarith [mul_pos (sub_pos.2 hκ1) (sub_pos.2 hab)]
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun α hα => (hden α hα.1 hα.2).ne'
  · intro α hα0 hα1
    set π := mix α hα0 hα1 π₀ π₁
    -- the mixture agrees with `π₀` outside `s`
    have hπ : ∀ x, x ≠ s → ∀ a, π.prob x a = π₀.prob x a := fun x hx a => by
      simp only [π, mix_prob, hprob x hx]
      ring
    obtain ⟨-, hVα⟩ := hline π hπ
    -- along the mixtures the advantage at `s` is `α B` and the denominator is `1 - α κ`
    have hnum : ∑ a, π.prob s a * qValue M γ V₀ s a - V₀ s = α * B := by
      have hsplit : ∑ a, π.prob s a * qValue M γ V₀ s a =
          (1 - α) * ∑ a, π₀.prob s a * qValue M γ V₀ s a +
            α * ∑ a, π₁.prob s a * qValue M γ V₀ s a := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by simp only [π, mix_prob]; ring
      rw [hsplit, hQ₀, hB]
      ring
    have hdenα : g s - γ * ∑ a, π.prob s a * ∑ s', M.prob s a s' * g s' = 1 - α * κ := by
      have hsplit : ∑ a, π.prob s a * ∑ s', M.prob s a s' * g s' =
          (1 - α) * ∑ a, π₀.prob s a * ∑ s', M.prob s a s' * g s' +
            α * ∑ a, π₁.prob s a * ∑ s', M.prob s a s' * g s' := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by simp only [π, mix_prob]; ring
      rw [hsplit, hκ, hD₁def]
      linear_combination (1 - α) * hD₀
    funext x
    have hx := hVα x
    rw [hnum, hdenα] at hx
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hV₁ x, show 1 - κ = D₁ by rw [hκ]; ring,
      show stochValue M γ hM hγ0 hγ1 π x = V₀ x + α * B / (1 - α * κ) * g x by linarith]
    have hd := (hden α hα0 hα1).ne'
    field_simp

/-- **The values of mixtures of two policies that differ in one state form a segment.** Let $M$
be a Markov decision process with finitely many states and actions and stochastic transition
probabilities, let $0 \le \gamma < 1$, write $V^\pi$ for the discounted value of a stationary
stochastic policy $\pi$, and let $\pi_0$ and $\pi_1$ be stationary stochastic policies that agree
in every state other than a state $s$. The values of the state-wise mixtures
$(1 - \alpha) \pi_0 + \alpha \pi_1$, $0 \le \alpha \le 1$, are exactly the points of the
segment from $V^{\pi_0}$ to $V^{\pi_1}$.

Source: derived here from `stochValue_sub_eq_div_mul_visits`. -/
theorem range_stochValue_mix (π₀ π₁ : StochasticPolicy S A) {s : S} (h : ∀ x ≠ s, π₁ x = π₀ x) :
    Set.range (fun α : Set.Icc (0 : ℝ) 1 =>
        stochValue M γ hM hγ0 hγ1 (mix α α.2.1 α.2.2 π₀ π₁)) =
      segment ℝ (stochValue M γ hM hγ0 hγ1 π₀) (stochValue M γ hM hγ0 hγ1 π₁) := by
  obtain ⟨c, hc0, hc1, hmono, hcont, hV⟩ := exists_stochValue_mix_eq_add_smul hM hγ0 hγ1 π₀ π₁ h
  rw [segment_eq_image']
  ext W
  constructor
  · rintro ⟨⟨α, hα⟩, rfl⟩
    refine ⟨c α, ⟨?_, ?_⟩, (hV α hα.1 hα.2).symm⟩
    · rw [← hc0]
      exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hα hα.1
    · rw [← hc1]
      exact hmono.monotoneOn hα ⟨zero_le_one, le_rfl⟩ hα.2
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨α, hα, rfl⟩ := intermediate_value_Icc zero_le_one hcont (by rwa [hc0, hc1])
    exact ⟨⟨α, hα⟩, (hV α hα.1 hα.2)⟩

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
