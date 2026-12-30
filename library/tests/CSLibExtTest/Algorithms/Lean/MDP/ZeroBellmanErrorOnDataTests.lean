/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ZeroBellmanErrorOnData

/-!
# Zero Bellman errors on a dataset: tests

Three pairs `0 → 1 → 2 → 2`, moving surely, with rewards `1, 0, 2` and the discount `1/2`; the value
of the policy is `2, 2, 4`.

* The dataset `{1, 2}` is closed under the policy: zero Bellman error on it gives the values `2` and
  `4`.
* The dataset `{0, 1}` is not closed: the pair `2` can be reached from `0` and from `1`, and zero
  Bellman error on it allows every value at `0`.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.ZeroBellmanErrorOnDataTests

open Matrix Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.ZeroBellmanErrorOnData

/-- The chain `0 → 1 → 2 → 2`. -/
def chain : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 1]

-- The chain is row-stochastic.
theorem chain_mem : chain ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp [chain, Fin.sum_univ_three]

/-- The rewards `1, 0, 2`. -/
def reward : Fin 3 → ℝ := ![1, 0, 2]

-- The value of the chain with discount `1/2` is `2, 2, 4`.
theorem value_eq : mrpValue chain chain_mem (γ := 1 / 2) (by norm_num) (by norm_num) reward =
    ![2, 2, 4] := by
  refine (eq_mrpValue chain_mem (by norm_num) (by norm_num) fun s ↦ ?_).symm
  fin_cases s <;> simp [chain, reward, Fin.sum_univ_three] <;> norm_num

-- On the closed dataset `{1, 2}`, zero Bellman error gives the values `2` and `4`.
example (Q : Fin 3 → ℝ) (hQ : ZeroBellmanErrorOn chain reward (1 / 2) {1, 2} Q) :
    Q 1 = 2 ∧ Q 2 = 4 := by
  have hclosed : ∀ x : Fin 3, x ∈ ({1, 2} : Set (Fin 3)) → ∀ z,
      Relation.ReflTransGen (fun y w ↦ y ∈ ({1, 2} : Set (Fin 3)) ∧ 0 < chain y w) x z →
        z ∈ ({1, 2} : Set (Fin 3)) := by
    intro x hx z hxz
    induction hxz with
    | refl => exact hx
    | @tail b c _ hstep ih =>
      obtain ⟨-, hpos⟩ := hstep
      clear hQ hx
      fin_cases b <;> fin_cases c <;> simp_all [chain]
  have key : ∀ x : Fin 3, x ∈ ({1, 2} : Set (Fin 3)) → Q x = ![2, 2, 4] x := by
    intro x hx
    have T := (tfae_zeroBellmanErrorOn chain_mem reward (γ := 1 / 2) (by norm_num) (by norm_num)
      {1, 2} x).1
    have h31 := T.out 3 1
    have h := h31.1 (hclosed x hx) Q hQ
    rw [h, value_eq]
  exact ⟨by simpa using key 1 (by simp), by simpa using key 2 (by simp)⟩

-- On the dataset `{0, 1}`, the pair `2` can be reached from `0`, so zero Bellman error allows
-- every value at `0`.
example (c : ℝ) : ∃ Q, ZeroBellmanErrorOn chain reward (1 / 2) {0, 1} Q ∧ Q 0 = c := by
  refine (tfae_zeroBellmanErrorOn chain_mem reward (γ := 1 / 2) (by norm_num) (by norm_num)
    {0, 1} 0).2 ⟨2, ?_, by simp⟩ c
  refine Relation.ReflTransGen.head (b := 1) ⟨by simp, by simp [chain]⟩ ?_
  exact Relation.ReflTransGen.single ⟨by simp, by simp [chain]⟩

-- On the dataset `{0, 1}`, a function with zero Bellman error and the value `5` at the pair `2` is
-- within `1/2 · 1 = 1/2` of the value at the pair `1`.
example (Q : Fin 3 → ℝ) (hQ : ZeroBellmanErrorOn chain reward (1 / 2) {0, 1} Q) (h2 : Q 2 = 5) :
    |Q 1 - 2| ≤ 1 / 2 := by
  have h := (zeroBellmanErrorOn_free_outside chain_mem reward (γ := 1 / 2) (by norm_num)
    (by norm_num) {0, 1}).2 Q hQ 1 (by simp)
  rw [value_eq] at h
  have hsup : (⨆ y : {y : Fin 3 // y ∉ ({0, 1} : Set (Fin 3))}, |Q y - ![2, 2, 4] y|) = 1 := by
    have hu : ∀ y : {y : Fin 3 // y ∉ ({0, 1} : Set (Fin 3))}, (y : Fin 3) = 2 := by
      rintro ⟨y, hy⟩
      fin_cases y
      · exact absurd (Or.inl rfl) hy
      · exact absurd (Or.inr rfl) hy
      · rfl
    have e : (fun y : {y : Fin 3 // y ∉ ({0, 1} : Set (Fin 3))} ↦ |Q y - ![2, 2, 4] y|) =
        fun _ ↦ 1 := by
      funext y
      rw [hu y, h2]
      norm_num
    rw [e]
    have : Nonempty {y : Fin 3 // y ∉ ({0, 1} : Set (Fin 3))} := ⟨⟨2, by simp⟩⟩
    exact ciSup_const
  rw [hsup] at h
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.ZeroBellmanErrorOnDataTests
