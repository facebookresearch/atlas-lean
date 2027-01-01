/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Coalition inequalities under bounded bilateral transfers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoreTransferCuts

open Finset

/-- **Net allocation after bilateral transfers.** From an allocation $x$, a net transfer
from $i$ to $j$, an arbitrary real number, subtracts that amount from $i$ and credits it to $j$.
Self-transfers have no effect. No lower bound is imposed on a player's resulting payoff. The
nonnegative capacity of each ordered pair, up to which transfers are independently selectable,
is imposed only in `robust`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines core stability for coalitions.
The bounded-transfer perturbation model is defined here. -/
def changed {I : Type*} [Fintype I] (x : I → ℝ) (t : I → I → ℝ) (i : I) :=
  x i + (∑ j, t j i) - (∑ j, t i j)

private theorem cut {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (x : I → ℝ)
    (t : I → I → ℝ) : (∑ i ∈ S, changed x t i) = (∑ i ∈ S, x i)+
      (∑ j ∈ Sᶜ,∑ i ∈ S, t j i) - (∑ i ∈ S,∑ j ∈ Sᶜ, t i j) := by
  have split (f : I → ℝ) : (∑ i, f i) = (∑ i ∈ S, f i) + (∑ i ∈ Sᶜ, f i) :=
    (sum_add_sum_compl S f).symm
  dsimp [changed]; rw [sum_sub_distrib, sum_add_distrib]
  simp_rw [split (fun j => t j _), split (fun j => t _ j)]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := S) (t := S), sum_comm (s := S) (t := Sᶜ)]
  ring

/-- **Exact coalition loss and robust coalition inequalities.** A coalition's least possible
post-transfer payoff is its original total minus the sum of capacities directed from its members
to outsiders. This value is attained. Consequently every permitted perturbation satisfies every
coalition's worth bound if and only if each original coalition surplus covers its outgoing capacity.
Every transfer preserves the grand total. Efficiency of $x$ is not assumed, so these inequalities
alone do not give core membership. The extremizing transfers may depend on the coalition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, gives the efficiency and coalition
conditions for the core. The sharp transfer-robustness test is proved here. -/
theorem robust {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (c : I → I → ℝ)
    (nc : ∀ i j, 0 ≤ c i j) (v : Finset I → ℝ) :
    let ok := fun t : I → I → ℝ => ∀ i j, t i j ∈ Set.Icc 0 (c i j)
    let lower := fun S : Finset I => (∑ i ∈ S, x i)-∑ i ∈ S,∑ j ∈ Sᶜ, c i j
    (∀ t, (∑ i, changed x t i) = ∑ i, x i) ∧
      (∀ S, IsLeast {z : ℝ | ∃ t, ok t ∧ z=∑ i ∈ S, changed x t i} (lower S)) ∧
      ((∀ t, ok t → ∀ S, v S ≤ ∑ i ∈ S, changed x t i) ↔ ∀ S, v S ≤ lower S) := by
  classical
  intro ok lower
  have least (S : Finset I) : IsLeast {z : ℝ | ∃ t, ok t ∧ z=∑ i ∈ S, changed x t i} (lower S) := by
    constructor
    · let T := fun i j => if i ∈ S ∧ j ∉ S then c i j else 0
      refine ⟨T, fun i j => by dsimp [T]; split_ifs <;> simp [Set.mem_Icc, nc], ?_⟩
      rw [cut]; have out (i) (hi : i ∈ S) : (∑ j ∈ Sᶜ, T i j) = ∑ j ∈ Sᶜ, c i j := by
        apply sum_congr rfl; intro j hj; simp [T, hi, mem_compl.mp hj]
      have ins (j) (hj : j ∈ Sᶜ) : (∑ i ∈ S, T j i)=0 := by simp [T, mem_compl.mp hj]
      rw [sum_congr rfl out, sum_congr rfl ins, sum_const_zero, add_zero]
    · rintro z ⟨t, h, rfl⟩; rw [cut]; dsimp only [lower]
      have a := sum_nonneg (s := Sᶜ) fun j _ => sum_nonneg (s := S) fun i _ => (h j i).1
      have b := sum_le_sum (s := S) fun i _ => sum_le_sum (s := Sᶜ) fun j _ => (h i j).2
      linarith
  refine ⟨?_, least,⟨?_, ?_⟩⟩
  · intro t; simpa using cut univ x t
  · intro h S; obtain ⟨t, ok, eq⟩ := (least S).1; rw [eq]; exact h t ok S
  · intro h t ok S; exact (h S).trans ((least S).2 ⟨t, ok, rfl⟩)

end MathlibExt.GameTheory.CoreTransferCuts
