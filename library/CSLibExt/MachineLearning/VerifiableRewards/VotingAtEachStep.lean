/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DecisionAmplification

/-!
# Voting at every step of a long task

A task has `H` steps. At each step `m` attempts are made from the same state, and the step is taken
as right when strictly more than half of the attempts are right; a tie or a minority counts as a
failure, whatever the wrong attempts say. The task is right when every step is right. The voting
bounds assume measurable attempts on a probability space. In the formulas, division by zero and the
logarithm of zero both give zero.

* If the attempts of each step are independent and each is right with probability at least
  `1/2 + γ`, `γ > 0`, all the steps are right with probability at least `1 - H e^{-2 γ² m}`, and at
  least `1 - δ` as soon as `m ≥ log(H / δ) / (2 γ²)`, `δ > 0`; no independence between steps is
  needed. This applies, at every step, the bound of the library for one majority of independent
  votes.
* If the vote vectors of the different steps are independent, the attempts of each step are
  independent, and each attempt is right with probability at most `p ≤ 1`, all the steps are right
  with probability at most `(1 - (1 - p)^m)^H ≤ exp(-H (1 - p)^m)`. So, for `0 < p < 1` and
  `δ < 1`, a success probability `1 - δ` needs `m ≥ log(H / log(1/(1 - δ))) / log(1/(1 - p))` votes
  per step: for fixed `0 < p < 1` and `0 < δ < 1`, at least of the order of `log H`.
* Complete answers: if the `H` steps of each of `N` answers are independent and each step is right
  with probability at most `p`, one of the answers is right with probability at most `N p^H`, even
  with a perfect check of complete answers; for `p > 0`, a success probability `1 - δ` needs
  `N ≥ (1 - δ) p^{-H}` answers: for fixed `0 < p < 1` and `δ < 1`, exponentially many in `H`.

## Statements

* `voting_at_each_step_reliable`: the lower bound for voting at every step.
* `voting_at_each_step_needs_log_votes`: the upper bound for voting at every step.
* `complete_answers_right_le`: the upper bound for complete answers.

## References

* J. von Neumann, *Probabilistic Logics and the Synthesis of Reliable Organisms from Unreliable
  Components*, Automata Studies, Princeton University Press, 1956 (not read; unverified).
* Valiant and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, 2022,
  Lecture 1, §2, Lemma 2.2 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Cslib.Complexity.BPPAmplification (majority)

namespace Cslib.MachineLearning.VerifiableRewards

/-! ### Products of probabilities -/

-- Under independence, the probability that every member of a family of Boolean random variables
-- takes a given value is the product of the probabilities.
private theorem measureReal_forall_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (X : ι → Ω → Bool) (h : iIndepFun X μ) (b : ι → Bool) :
    μ.real {ω | ∀ i, X i ω = b i} = ∏ i, μ.real {ω | X i ω = b i} := by
  have := h.measure_inter_preimage_eq_mul Finset.univ (sets := fun i ↦ {b i})
    (fun _ _ ↦ MeasurableSet.of_discrete)
  simp only [Finset.mem_univ, Set.iInter_true] at this
  have e : {ω | ∀ i, X i ω = b i} = ⋂ i, X i ⁻¹' {b i} := by ext; simp
  rw [measureReal_def, e, this, ENNReal.toReal_prod]
  rfl

-- A right majority contains a right vote.
private theorem exists_of_majority {m : ℕ} {x : Fin m → Bool} (h : majority x = true) :
    ∃ i, x i = true := by
  unfold majority at h
  have hpos : 0 < (Finset.univ.filter fun i ↦ x i = true).card := by
    have := of_decide_eq_true h; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

/-- **With $m$ measurable votes per step, independent within each step and each right with
probability at least $1/2 + \gamma$ for $\gamma > 0$, all $H$ strict majorities are right with
probability at least $1 - H e^{-2\gamma^2 m}$.** Let $(\Omega, \mu)$ be a probability space, $H$ a
number of steps and $m$ a number of attempts per step, and for every step $k$ and attempt $i$ let
$V_{k,i}$ be a measurable random variable with values true or false, true when the attempt is right.
Suppose that for every step $k$ the attempts $V_{k,0}, \dots, V_{k,m-1}$ are independent, and that
each attempt is wrong with probability at most $1/2 - \gamma$, where $\gamma > 0$. Say that step $k$
is right when strictly more than $m/2$ of its attempts are right. Then:

1. all the steps are right with probability at least $1 - H e^{-2\gamma^2 m}$;
2. for every $\delta > 0$ with $m \ge \log(H / \delta) / (2\gamma^2)$, all the steps are right with
   probability at least $1 - \delta$, with $\log 0 = 0$ for $H = 0$.

Source: for one step ($H = 1$), item 1 is the bound for the majority of independent votes in Valiant
and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, 2022, Lecture 1, §2,
Lemma 2.2 (not read; unverified). The use of majority votes of unreliable components to make a
computation reliable is the subject of J. von Neumann, *Probabilistic Logics and the Synthesis of
Reliable Organisms from Unreliable Components*, Automata Studies, Princeton University Press, 1956
(not read; unverified). Derived here: the bound for $H$ steps and item 2, with their proofs. -/
theorem voting_at_each_step_reliable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H m : ℕ} (v : Fin H → Fin m → Ω → Bool)
    (hv : ∀ k i, Measurable (v k i)) (hind : ∀ k, iIndepFun (v k) μ) {γ : ℝ} (hγ : 0 < γ)
    (hgood : ∀ k i, μ.real {ω | v k i ω = false} ≤ 1 / 2 - γ) :
    1 - H * Real.exp (-2 * γ ^ 2 * m) ≤ μ.real {ω | ∀ k, majority (fun i ↦ v k i ω) = true} ∧
      ∀ δ : ℝ, 0 < δ → Real.log (H / δ) / (2 * γ ^ 2) ≤ m →
        1 - δ ≤ μ.real {ω | ∀ k, majority (fun i ↦ v k i ω) = true} := by
  set S := {ω | ∀ k, majority (fun i ↦ v k i ω) = true} with hS
  -- The complement is the union of the failures of the steps.
  have hcompl : Sᶜ = ⋃ k, {ω | majority (fun i ↦ v k i ω) = false} := by
    ext ω; simp [hS]
  have hfail : μ.real Sᶜ ≤ H * Real.exp (-2 * γ ^ 2 * m) := by
    rw [hcompl]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ k, μ.real {ω | majority (fun i ↦ v k i ω) = false}
        ≤ ∑ _k : Fin H, Real.exp (-2 * γ ^ 2 * m) := Finset.sum_le_sum fun k _ ↦
          Cslib.Algorithms.Lean.RandomizedConversion.majority_failure_le μ (v k) (hv k)
            (hind k) hγ (hgood k)
      _ = H * Real.exp (-2 * γ ^ 2 * m) := by simp
  have hone : 1 ≤ μ.real S + μ.real Sᶜ := by
    have := measureReal_union_le (μ := μ) S Sᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  have hmain : 1 - H * Real.exp (-2 * γ ^ 2 * m) ≤ μ.real S := by linarith
  refine ⟨hmain, fun δ hδ hm ↦ hmain.trans' ?_⟩
  -- `H e^{-2 γ² m} ≤ δ` when `m ≥ log(H / δ) / (2 γ²)`.
  rcases Nat.eq_zero_or_pos H with h0 | hH
  · subst h0; simp; linarith
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 : Real.log (H / δ) ≤ 2 * γ ^ 2 * m := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hm
  have h2 : Real.exp (-2 * γ ^ 2 * m) ≤ δ / H := by
    rw [show -2 * γ ^ 2 * m = -(2 * γ ^ 2 * m) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    calc H / δ = Real.exp (Real.log (H / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * γ ^ 2 * m) := Real.exp_le_exp.2 h1
  have : H * Real.exp (-2 * γ ^ 2 * m) ≤ δ := by
    calc (H : ℝ) * Real.exp (-2 * γ ^ 2 * m) ≤ H * (δ / H) :=
          mul_le_mul_of_nonneg_left h2 hH'.le
      _ = δ := by field_simp
  linarith

/-- **With independent step vectors of $m$ independent measurable votes each, each vote right with
probability at most $p \le 1$, all $H$ strict majorities are right with probability at most
$(1-(1-p)^m)^H$.** Let $(\Omega, \mu)$ be a probability space, $H$ a number of steps and $m$ a
number of attempts per step, and for every step $k$ and attempt $i$ let $V_{k,i}$ be a measurable
random variable with values true or false, true when the attempt is right. Suppose that the vectors
$(V_{k,0}, \dots, V_{k,m-1})$ of the different steps are independent, that for every step the
attempts $V_{k,0}, \dots, V_{k,m-1}$ are independent, and that each attempt is right with
probability at most $p$, where $p \le 1$. Say that step $k$ is right when strictly more than $m/2$
of its attempts are right. Then:

1. all the steps are right with probability at most $(1 - (1 - p)^m)^H$;
2. $(1 - (1 - p)^m)^H \le \exp(-H (1 - p)^m)$;
3. if $0 < p < 1$, $\delta < 1$ and all the steps are right with probability at least $1 - \delta$,
   then $m \ge \log\bigl(H / \log(1/(1 - \delta))\bigr) / \log(1/(1 - p))$, the numerator being
   read as $0$ when $H = 0$ or $\delta = 0$.

Source: derived here. -/
theorem voting_at_each_step_needs_log_votes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H m : ℕ} (v : Fin H → Fin m → Ω → Bool) (hv : ∀ k i, Measurable (v k i))
    (hsteps : iIndepFun (fun k ω ↦ (v k · ω)) μ) (hind : ∀ k, iIndepFun (v k) μ) {p : ℝ}
    (hp : p ≤ 1) (hright : ∀ k i, μ.real {ω | v k i ω = true} ≤ p) :
    μ.real {ω | ∀ k, majority (fun i ↦ v k i ω) = true} ≤ (1 - (1 - p) ^ m) ^ H ∧
      (1 - (1 - p) ^ m) ^ H ≤ Real.exp (-(H * (1 - p) ^ m)) ∧
      ∀ δ : ℝ, 0 < p → p < 1 → δ < 1 →
        1 - δ ≤ μ.real {ω | ∀ k, majority (fun i ↦ v k i ω) = true} →
          Real.log (H / Real.log (1 / (1 - δ))) / Real.log (1 / (1 - p)) ≤ m := by
  have := hsteps.isProbabilityMeasure
  set w : Fin H → Ω → (Fin m → Bool) := fun k ω ↦ (v k · ω) with hw
  have hwm : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_iff.2 fun i ↦ hv k i
  set A : Set (Fin m → Bool) := {x | ∃ i, x i = true} with hA
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  -- The probability that a step has a right vote.
  have hstep : ∀ k, μ.real (w k ⁻¹' A) ≤ 1 - (1 - p) ^ m := fun k ↦ by
    have hc : (w k ⁻¹' A)ᶜ = {ω | ∀ i, v k i ω = false} := by ext; simp [hw, hA]
    have h1 : μ.real (w k ⁻¹' A) = 1 - μ.real {ω | ∀ i, v k i ω = false} := by
      rw [← hc, probReal_compl_eq_one_sub (hAm.preimage (hwm k))]; ring
    rw [h1, measureReal_forall_eq (v k) (hind k) fun _ ↦ false]
    have hfalse : ∀ i, 1 - p ≤ μ.real {ω | v k i ω = false} := fun i ↦ by
      have hc' : {ω | v k i ω = false} = {ω | v k i ω = true}ᶜ := by ext; simp
      rw [hc', probReal_compl_eq_one_sub (measurableSet_eq_fun (hv k i) measurable_const)]
      linarith [hright k i]
    have : (1 - p) ^ m ≤ ∏ i, μ.real {ω | v k i ω = false} := by
      calc (1 - p) ^ m = ∏ _i : Fin m, (1 - p) := by simp
        _ ≤ ∏ i, μ.real {ω | v k i ω = false} :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ hfalse i
    linarith
  -- The steps are independent.
  have hall : μ.real (⋂ k, w k ⁻¹' A) = ∏ k, μ.real (w k ⁻¹' A) := by
    have := hsteps.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ A)
      (fun _ _ ↦ hAm)
    simp only [Finset.mem_univ, Set.iInter_true] at this
    rw [measureReal_def, this, ENNReal.toReal_prod]
    rfl
  have hsub : {ω | ∀ k, majority (fun i ↦ v k i ω) = true} ⊆ ⋂ k, w k ⁻¹' A := fun ω h ↦
    Set.mem_iInter.2 fun k ↦ exists_of_majority (h k)
  have h1 : μ.real {ω | ∀ k, majority (fun i ↦ v k i ω) = true} ≤ (1 - (1 - p) ^ m) ^ H := by
    refine (measureReal_mono hsub).trans ?_
    rw [hall]
    calc ∏ k, μ.real (w k ⁻¹' A) ≤ ∏ _k : Fin H, (1 - (1 - p) ^ m) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun k _ ↦ hstep k
      _ = (1 - (1 - p) ^ m) ^ H := by simp
  have h2 : (1 - (1 - p) ^ m) ^ H ≤ Real.exp (-(H * (1 - p) ^ m)) := by
    -- `1 - x ≤ e^{-x}`.
    rcases Nat.eq_zero_or_pos H with hH | hH
    · subst hH; simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [pow_zero, sub_self, zero_pow hH.ne']
      exact (Real.exp_pos _).le
    have hp0 : 0 ≤ p := by
      have := hright ⟨0, hH⟩ ⟨0, hm⟩
      linarith [measureReal_nonneg (μ := μ) (s := {ω | v ⟨0, hH⟩ ⟨0, hm⟩ ω = true})]
    have hx0 : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
    have hx1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc (1 - (1 - p) ^ m) ^ H ≤ (Real.exp (-(1 - p) ^ m)) ^ H :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 - p) ^ m)]) H
      _ = Real.exp (-(H * (1 - p) ^ m)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine ⟨h1, h2, fun δ hp0 hp1 hδ h ↦ ?_⟩
  have hl : 0 < Real.log (1 / (1 - p)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  rw [div_le_iff₀ hl]
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH
    simpa using mul_nonneg (Nat.cast_nonneg m) hl.le
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hx : 0 < (1 - p) ^ m := pow_pos (by linarith) m
  -- `H (1 - p)^m ≤ log (1 / (1 - δ))`
  have h3 : H * (1 - p) ^ m ≤ Real.log (1 / (1 - δ)) := by
    have := (Real.log_le_iff_le_exp (by linarith : (0 : ℝ) < 1 - δ)).2 ((h.trans h1).trans h2)
    rw [one_div, Real.log_inv]
    linarith
  have hL : 0 < Real.log (1 / (1 - δ)) := (mul_pos hH' hx).trans_le h3
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos hH' hL) ?_
  rw [div_le_iff₀ hL, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ hx]
  exact h3

/-- **One of $N$ complete answers of $H$ independent steps, each right with probability at most
$p$, is right with probability at most $N p^H$.** Let $(\Omega, \mu)$ be a probability space, and
for every answer $j < N$ and step $k < H$ let $A_{j,k}$ be a random variable with values true or
false, true when step $k$ of answer $j$ is right. Suppose that for every answer the steps
$A_{j,0}, \dots, A_{j,H-1}$ are independent, and that each step of each answer is right with
probability at most $p$. Say that an answer is right when all its steps are right. Then:

1. some answer is right with probability at most $N p^H$;
2. if $p > 0$, then $N \ge (1 - \delta) / p^H$ for every $\delta$ such that some answer is right
   with probability at least $1 - \delta$.

Source: derived here. -/
theorem complete_answers_right_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N H : ℕ}
    (a : Fin N → Fin H → Ω → Bool) (hind : ∀ j, iIndepFun (a j) μ) {p : ℝ}
    (hright : ∀ j k, μ.real {ω | a j k ω = true} ≤ p) :
    μ.real {ω | ∃ j, ∀ k, a j k ω = true} ≤ N * p ^ H ∧
      (0 < p → ∀ δ : ℝ, 1 - δ ≤ μ.real {ω | ∃ j, ∀ k, a j k ω = true} →
        (1 - δ) / p ^ H ≤ N) := by
  have hbound : μ.real {ω | ∃ j, ∀ k, a j k ω = true} ≤ N * p ^ H := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    have := (hind ⟨0, hN⟩).isProbabilityMeasure
    have e : {ω | ∃ j, ∀ k, a j k ω = true} = ⋃ j, {ω | ∀ k, a j k ω = true} := by
      ext; simp
    rw [e]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ j, μ.real {ω | ∀ k, a j k ω = true} ≤ ∑ _j : Fin N, p ^ H :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [measureReal_forall_eq (a j) (hind j) fun _ ↦ true]
            calc ∏ k, μ.real {ω | a j k ω = true} ≤ ∏ _k : Fin H, p :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun k _ ↦ hright j k
              _ = p ^ H := by simp
      _ = N * p ^ H := by simp
  refine ⟨hbound, fun hp δ hδ ↦ ?_⟩
  rw [div_le_iff₀ (pow_pos hp H)]
  linarith

end Cslib.MachineLearning.VerifiableRewards
