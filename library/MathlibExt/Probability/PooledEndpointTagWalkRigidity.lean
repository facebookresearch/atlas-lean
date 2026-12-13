/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Pooled endpoint tags on walk steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan represents a walk by its transition matrix. This
inverse for an unnormalized endpoint-sum detector is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PooledEndpointTagWalkRigidity
open Finset

/-- **Unnormalized pooled tag count for a labeled walk step.**
On a finite state set, a step from $i$ to $j$ contributes the sum of both endpoint sensitivities
to the meter, counting a self-loop twice. Its expected bill is the transition probability times
that sum; the register does not distinguish which endpoint supplied a tag. No row is renormalized
by its observed tag mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan uses a matrix of transition probabilities. The pooled
endpoint-tag experiment is defined here. -/
def tagged {I : Type*} (P : I → I → ℝ) (a : I → ℝ) (i j : I) := P i j*(a i+a j)

/-- **The kernel is unique; tag ambiguity alternates along every supported step.**
Assume positive sensitivities, stochastic rows in both fits, and directed
reachability between all sites of the reference model. Equal pooled readings
then fix the full kernel, including missing transitions. The two sensitivity
vectors may differ only by opposite increments at opposite ends of every live
edge. These increments preserve all readings. If even one live self-loop is
present there is no ambiguity anywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan studies finite walks via their transition operators.
This inverse for a combined tag table, without separate origin and destination counts, is derived
here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (p q : I → I → ℝ) (a b : I → ℝ)
    (pos : ∀ i, 0 < a i ∧ 0 < b i) (nn : ∀ i j, 0 ≤ p i j ∧ 0 ≤ q i j)
    (row : ∀ i, (∑ j, p i j) = 1 ∧ (∑ j, q i j) = 1)
    (reach : ∀ i j, Relation.ReflTransGen (fun u v ↦ 0 < p u v) i j) :
    let same := ∀ i j,tagged p a i j=tagged q b i j
    (same ↔ p=q ∧ ∀ i j,0<p i j → b i-a i= -(b j-a j)) ∧
      ((∃ i,0<p i i) → same → a=b) := by
  classical
  intro same
  have forward (h : same) : p=q ∧ ∀ i j,0<p i j → b i-a i= -(b j-a j) := by
    let d := fun i ↦ b i-a i; let w := fun i j ↦ q i j/(a i+a j)
    have ap i j := add_pos (pos i).1 (pos j).1
    have iden i j : w i j*(d i+d j)=p i j-q i j := by
      have z := h i j; dsimp only [w,d,tagged] at *
      field_simp [(ap i j).ne']; linear_combination -z
    have zero i : ∑ j,w i j*(d i+d j)=0 := by
      simp only [iden,sum_sub_distrib,(row i).1,(row i).2,sub_self]
    have non i j : 0≤w i j := div_nonneg (nn i j).2 (ap i j).le
    have nz i j (live : 0<p i j) : w i j≠0 := by
      apply div_ne_zero _ (ap i j).ne'; intro z
      have hh := h i j; dsimp only [tagged] at hh; rw [z,zero_mul] at hh
      exact mul_ne_zero live.ne' (ap i j).ne' hh
    obtain ⟨s,_,mx⟩ := exists_max_image univ (fun i ↦ |d i|) ⟨o,mem_univ _⟩
    have edge i (maximal : |d i|=|d s|) j (live : 0<p i j) : d i= -d j := by
      have bd k : |d k|≤|d i| := maximal ▸ mx k (mem_univ _)
      by_cases nonneg : 0≤d i
      · have sign k (_ : k∈(univ : Finset I)) : 0≤w i k*(d i+d k) := by
          have l := (abs_le.mp (bd k)).1; rw [abs_of_nonneg nonneg] at l
          exact mul_nonneg (non i k) (by linarith only [l])
        have u := (sum_eq_zero_iff_of_nonneg sign).mp (zero i) j (mem_univ _)
        linarith only [(mul_eq_zero.mp u).resolve_left (nz i j live)]
      · have sign k (_ : k∈(univ : Finset I)) : w i k*(d i+d k)≤0 := by
          have l := (abs_le.mp (bd k)).2; rw [abs_of_nonpos (le_of_not_ge nonneg)] at l
          exact mul_nonpos_of_nonneg_of_nonpos (non i k) (by linarith only [l])
        have u := (sum_eq_zero_iff_of_nonpos sign).mp (zero i) j (mem_univ _)
        linarith only [(mul_eq_zero.mp u).resolve_left (nz i j live)]
    have all i : |d i|=|d s| := by
      induction reach s i with
      | refl => rfl
      | tail _ h ih => have z := edge _ ih _ h; rwa [z,abs_neg] at ih
    have edges i j h := edge i (all i) j h
    refine ⟨?_,edges⟩; funext i j; by_cases live : 0<p i j
    · have z := iden i j; rw [edges i j live,neg_add_cancel,mul_zero] at z; linarith only [z]
    · have z : p i j=0 := le_antisymm (le_of_not_gt live) (nn i j).1
      have hh := h i j; dsimp only [tagged] at hh; rw [z,zero_mul] at hh
      rw [z]; exact ((mul_eq_zero.mp hh.symm).resolve_right (add_pos (pos i).2 (pos j).2).ne').symm
  refine ⟨⟨forward,?_⟩,?_⟩
  · rintro ⟨rfl,h⟩ i j; dsimp only [tagged]; by_cases live : 0<p i j
    · rw [show a i+a j=b i+b j by linarith only [h i j live]]
    · rw [le_antisymm (le_of_not_gt live) (nn i j).1,zero_mul,zero_mul]
  · rintro ⟨s,loop⟩ h; have steps := (forward h).2; funext i
    induction reach s i with
    | refl => linarith only [steps s s loop]
    | tail _ e ih => linarith only [steps _ _ e,ih]

end MathlibExt.Probability.PooledEndpointTagWalkRigidity
