/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.BehaviorTree.FiniteTime
import Mathlib.Tactic.Linarith

/-!
# Sequence compositions of finite-time-successful behavior trees

If the first child of a sequence is finite time successful and its success region is exactly the
region of attraction of the second child together with the second child's success region, then
the second child never leaves the first child's success region while it runs. The sequence is then
finite time successful on the union of the two regions of attraction, its time bound is the sum
of the two time bounds, and it succeeds exactly where the second child does.

## Main results

* `Cslib.Planning.BehaviorTree.Tree.sequence_finiteTimeSuccessful`: Lemma 5.2 of Colledanchise
  and Ögren, robustness and efficiency of sequence compositions.

## References

* M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press,
  2018, read in the authors' posting arXiv:1709.00084v6: §5.1, Definitions 5.1 and 5.2 and
  Assumption 5.1, pp. 63–64, and §5.2, Definition 5.5, p. 66, Lemma 5.2 and Example 5.1, p. 67.
-/

@[expose] public section

namespace Cslib.Planning.BehaviorTree.Tree

variable {X : Type*} {δ : TimeStep}

-- Running `k + j` ticks from `x` is running `j` ticks from the state after `k` ticks.
private lemma stateAt_add (T : Tree X δ) (x : X) (k j : ℕ) :
    T.stateAt x (k + j) = T.stateAt (T.stateAt x k) j := by
  simp only [stateAt]
  rw [add_comm, Function.iterate_add_apply]

-- While the first child does not return `s` along its own trajectory, the switch follows it.
private lemma switchOn_stateAt_eq_left {s : Status} {a b : Tree X δ} {x : X} {k : ℕ}
    (h : ∀ j < k, a.status (a.stateAt x j) ≠ s) :
    ∀ j ≤ k, (switchOn s a b).stateAt x j = a.stateAt x j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stateAt, stateAt, Function.iterate_succ_apply', Function.iterate_succ_apply', ← stateAt,
      ← stateAt, ih (by omega)]
    simp [switchOn, h j (by omega)]

-- While the first child returns `s` along the second child's trajectory, the switch follows the
-- second child.
private lemma switchOn_stateAt_eq_right {s : Status} {a b : Tree X δ} {x : X} {k : ℕ}
    (h : ∀ j < k, a.status (b.stateAt x j) = s) :
    ∀ j ≤ k, (switchOn s a b).stateAt x j = b.stateAt x j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stateAt, stateAt, Function.iterate_succ_apply', Function.iterate_succ_apply', ← stateAt,
      ← stateAt, ih (by omega)]
    simp [switchOn, h j (by omega)]

/-- **Sequence compositions of finite-time-successful behavior trees.** Let $T_1$ and $T_2$ be
behavior trees with the same states and the same time step $\delta > 0$, and let
$\mathcal S_1$ and $\mathcal S_2$ be their success regions. For $i = 1, 2$, suppose that $T_i$ is
finite time successful with region of attraction $\mathcal R'_i$ and time bound $\tau_i \ge 0$:
$\mathcal R'_i$ lies in the running region of $T_i$, and from every state $x \in \mathcal R'_i$ the
trajectory of $T_i$ reaches $\mathcal S_i$ at some tick $k$ with $k \delta \le \tau_i$, staying in
$\mathcal R'_i$ at all earlier ticks. Suppose also that
$\mathcal S_1 = \mathcal R'_2 \cup \mathcal S_2$. Then the sequence
$T_0 = \mathrm{Sequence}(T_1, T_2)$:

1. is finite time successful with region of attraction $\mathcal R'_1 \cup \mathcal R'_2$;
2. has the time bound $\tau_1 + \tau_2$ there: from every state
   $x \in \mathcal R'_1 \cup \mathcal R'_2$ its trajectory reaches its success region at some
   tick $k$ with $k \delta \le \tau_1 + \tau_2$, staying in $\mathcal R'_1 \cup \mathcal R'_2$ at
   all earlier ticks;
3. has the success region $\mathcal S_0 = \mathcal S_1 \cap \mathcal S_2$, and
   $\mathcal S_1 \cap \mathcal S_2 = \mathcal S_2$.

The time bounds are nonnegative, as times are: with an empty region of attraction every real
number is a time bound, and adding a negative one could fall below the other bound.

Source: M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*,
CRC Press, 2018, in the numbering of the authors' posting arXiv:1709.00084v6 (the version read):
Lemma 5.2 with its proof (§5.2, p. 67), which is stated there for trees on $\mathbb R^n$ with a
common time step (Definition 5.1 and Assumption 5.1, pp. 63–64), the sequence composition of
Definition 5.2 (p. 64) and finite time success as in Definition 5.5 (p. 66). -/
theorem sequence_finiteTimeSuccessful (T₁ T₂ : Tree X δ) (R₁ R₂ : Set X) (τ₁ τ₂ : ℝ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hR₁ : R₁ ⊆ T₁.region .running)
    (h₁ : ∀ x ∈ R₁, ∃ k : ℕ, sampleTime δ 0 k ≤ τ₁ ∧ T₁.stateAt x k ∈ T₁.region .success ∧
      ∀ j < k, T₁.stateAt x j ∈ R₁)
    (hR₂ : R₂ ⊆ T₂.region .running)
    (h₂ : ∀ x ∈ R₂, ∃ k : ℕ, sampleTime δ 0 k ≤ τ₂ ∧ T₂.stateAt x k ∈ T₂.region .success ∧
      ∀ j < k, T₂.stateAt x j ∈ R₂)
    (hS : T₁.region .success = R₂ ∪ T₂.region .success) :
    (sequence T₁ T₂).FiniteTimeSuccessful (R₁ ∪ R₂) ∧
    (∀ x ∈ R₁ ∪ R₂, ∃ k : ℕ, sampleTime δ 0 k ≤ τ₁ + τ₂ ∧
      (sequence T₁ T₂).stateAt x k ∈ (sequence T₁ T₂).region .success ∧
      ∀ j < k, (sequence T₁ T₂).stateAt x j ∈ R₁ ∪ R₂) ∧
    (sequence T₁ T₂).region .success = T₁.region .success ∩ T₂.region .success ∧
    T₁.region .success ∩ T₂.region .success = T₂.region .success := by
  have hR₂₁ : R₂ ⊆ T₁.region .success := hS ▸ Set.subset_union_left
  have hS₂₁ : T₂.region .success ⊆ T₁.region .success := hS ▸ Set.subset_union_right
  have hsucc := sequence_success_region T₁ T₂
  have hinter : T₁.region .success ∩ T₂.region .success = T₂.region .success :=
    Set.inter_eq_right.mpr hS₂₁
  -- From a state of `R₂` the sequence follows `T₂` until it succeeds, as `R₂ ⊆ S₁`.
  have phase₂ : ∀ y ∈ R₂, ∃ k : ℕ, sampleTime δ 0 k ≤ τ₂ ∧
      (sequence T₁ T₂).stateAt y k ∈ (sequence T₁ T₂).region .success ∧
      ∀ j < k, (sequence T₁ T₂).stateAt y j ∈ R₂ := by
    intro y hy
    obtain ⟨k, hk, hks, hpre⟩ := h₂ y hy
    have heq : ∀ j ≤ k, (sequence T₁ T₂).stateAt y j = T₂.stateAt y j :=
      switchOn_stateAt_eq_right fun j hj => (mem_region _ _ _).mp (hR₂₁ (hpre j hj))
    refine ⟨k, hk, ?_, fun j hj => ?_⟩
    · rw [hsucc, hinter, heq k le_rfl]
      exact hks
    · rw [heq j hj.le]
      exact hpre j hj
  -- From a state of `R₁` the sequence follows `T₁` until it reaches `S₁ = R₂ ∪ S₂`.
  have hbound : ∀ x ∈ R₁ ∪ R₂, ∃ k : ℕ, sampleTime δ 0 k ≤ τ₁ + τ₂ ∧
      (sequence T₁ T₂).stateAt x k ∈ (sequence T₁ T₂).region .success ∧
      ∀ j < k, (sequence T₁ T₂).stateAt x j ∈ R₁ ∪ R₂ := by
    rintro x (hx | hx)
    · obtain ⟨k₁, hk₁, hk₁s, hpre₁⟩ := h₁ x hx
      have heq : ∀ j ≤ k₁, (sequence T₁ T₂).stateAt x j = T₁.stateAt x j :=
        switchOn_stateAt_eq_left fun j hj => by
          rw [(mem_region _ _ _).mp (hR₁ (hpre₁ j hj))]
          decide
      rw [hS] at hk₁s
      rcases hk₁s with hy | hy
      · -- The state has reached `R₂`: the sequence now follows `T₂`.
        obtain ⟨k₂, hk₂, hk₂s, hpre₂⟩ := phase₂ _ hy
        refine ⟨k₁ + k₂, ?_, ?_, fun j hj => ?_⟩
        · simp only [sampleTime, zero_add, Nat.cast_add, add_mul] at hk₁ hk₂ ⊢
          linarith
        · rw [stateAt_add, heq k₁ le_rfl]
          exact hk₂s
        · by_cases hjk : j < k₁
          · rw [heq j hjk.le]
            exact Or.inl (hpre₁ j hjk)
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjk)
            rw [stateAt_add, heq k₁ le_rfl]
            exact Or.inr (hpre₂ i (by omega))
      · -- The state has reached `S₂` directly.
        refine ⟨k₁, by linarith, ?_, fun j hj => ?_⟩
        · rw [hsucc, hinter, heq k₁ le_rfl]
          exact hy
        · rw [heq j hj.le]
          exact Or.inl (hpre₁ j hj)
    · obtain ⟨k, hk, hks, hpre⟩ := phase₂ x hx
      exact ⟨k, by linarith, hks, fun j hj => Or.inr (hpre j hj)⟩
  -- The regions of attraction lie in the sequence's running region.
  have hrun : R₁ ∪ R₂ ⊆ (sequence T₁ T₂).region .running := by
    rintro x (hx | hx)
    · have h := (mem_region _ _ _).mp (hR₁ hx)
      change (switchOn .success T₁ T₂).status x = .running
      simp [switchOn, h]
    · have h := (mem_region _ _ _).mp (hR₂₁ hx)
      have h' := (mem_region _ _ _).mp (hR₂ hx)
      change (switchOn .success T₁ T₂).status x = .running
      simp [switchOn, h, h']
  exact ⟨⟨hrun, τ₁ + τ₂, hbound⟩, hbound, hsucc, hinter⟩

end Cslib.Planning.BehaviorTree.Tree
