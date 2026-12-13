/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Recovering two- and three-witness credit under hidden scan reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan assigns satisfying inputs to their earliest
satisfied clause. This sparse order perturbation audit with a hidden reversal rate is derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversedSwapTripleCredit
open Finset

/-- **Signed transfer across an adjacent priority swap with hidden scan reversal.**
Assume each assignment witnessing the tested adjacent pair witnesses at most one other
clause. Choose the common scan direction independently of the assignment. For the tested
pair, $a$ is the mass witnessing just that pair. The mass
$t_j$ also witnesses one third clause $j$. $S$ lists the possible third clauses
placed earlier. If scanning forward, neither swapped key is blocked when the
third witness is later; if scanning backward, the later third witnesses block
instead and the swap changes credit in the opposite direction. Other assignments
cannot transfer credit across this swap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan partitions successes by the first satisfied clause.
This signed contrast uses an unknown common probability of scanning the opposite order. -/
noncomputable def transfer {J : Type*} [Fintype J] [DecidableEq J] (a : ℝ) (t : J → ℝ)
    (r : ℝ) (S : Finset J) :=
  (1-r)*(a+∑ j,if j∈S then 0 else t j)-r*(a+∑ j∈S,t j)

private theorem peel {J : Type*} [Fintype J] [DecidableEq J] (a r : ℝ) (t : J → ℝ) (j : J) :
    transfer a t r ∅-transfer a t r {j}=t j := by
  classical
  have partition : (∑ k,if k∈({j}:Finset J) then 0 else t k)+
      (∑ k,if k=j then t k else 0)=∑ k,t k := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro k _; by_cases h : k=j <;> simp [h]
  simp only [sum_ite_eq',mem_univ,ite_true] at partition
  simp only [transfer,notMem_empty,ite_false,sum_empty,add_zero,sum_singleton]
  linear_combination (1-r)*(-partition)

/-- **Sparse swap contrasts recover triple masses and calibrate the direction mixture.**
With finitely many pairs and labels, test every adjacent pair with no preceding third label,
then with each possible third label alone preceding it. Competing models have the same aggregate
pure pair mass. Assume twice this aggregate plus total third-witness incidence mass is nonzero,
as for nonnegative masses with a live tested incidence. All contrasts agree exactly when the
reversal rates and third-witness tables agree and either the pure pair masses agree or the scan
direction is fair. At a fair direction the contrasts for every prefix are independent of
the pure pair mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan uses the first satisfied clause to assign witness
credit. Sparse recovery under unmarked reversal, and the exact ambiguity at a fair direction, are
derived here. -/
theorem identify {E J : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    (p q : E → ℝ) (t T : E → J → ℝ) (r R : ℝ) (budget : ∑ e, p e = ∑ e, q e)
    (live : 2 * (∑ e, p e) + (∑ e, ∑ j, t e j) ≠ 0) :
    ((∀ e,transfer (p e) (t e) r ∅=transfer (q e) (T e) R ∅ ∧
      ∀ j,transfer (p e) (t e) r {j}=transfer (q e) (T e) R {j}) ↔
      r=R ∧ t=T ∧ (2*r=1 ∨ p=q)) ∧
      ∀ a b : ℝ,∀ u : J → ℝ,∀ S,transfer a u (1/2) S=transfer b u (1/2) S := by
  classical
  constructor
  · constructor
    · intro obs; have table : t=T := by
        funext e j; rw [←peel (p e) r (t e) j,←peel (q e) R (T e) j,(obs e).1,(obs e).2 j]
      subst T
      have clean e := (obs e).1
      simp only [transfer,notMem_empty,ite_false,sum_empty,add_zero] at clean
      have lin e : (1-2*r)*p e+(1-r)*(∑ j,t e j)=(1-2*R)*q e+(1-R)*(∑ j,t e j) := by
        linear_combination clean e
      have total := sum_congr (s₁:=(univ : Finset E)) rfl (fun e _ ↦ lin e)
      simp only [sum_add_distrib,←mul_sum] at total; rw [←budget] at total
      have same : r=R := by apply mul_right_cancel₀ live; linear_combination -total
      subst R; refine ⟨rfl,rfl,?_⟩; by_cases h : 2*r=1
      · exact .inl h
      · right; funext e; apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
        linear_combination lin e
    · rintro ⟨rfl,rfl,half|rfl⟩ e
      · have eq (S : Finset J) : transfer (p e) (t e) r S=transfer (q e) (t e) r S := by
          dsimp only [transfer]; linear_combination (q e-p e)*half
        exact ⟨eq _,fun j ↦ eq {j}⟩
      · exact ⟨rfl,fun _ ↦ rfl⟩
  · intro a b u S; dsimp only [transfer]; ring

end MathlibExt.Probability.ReversedSwapTripleCredit
