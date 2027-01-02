/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two-tick observations sorted by the position of the hold

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed transitions and loops, pp. 35–37. Vadhan defines finite walk transitions with
self-loops. The hold-order inverse and homogeneous ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HoldOrderWalkIdentification
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Two ordered hold rates for a move between distinct sites.** The first places
the hold before the move, the second after it. Two consecutive self-loops are excluded.
For a time-homogeneous Markov walk started at $i$, these are path probabilities conditional
only on that start, not on retention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed transitions and loops, pp. 35–37. Vadhan defines transition probabilities for
directed walks with loops. The ordered hold measurements are defined here. -/
def report (P : I → I → ℝ) (i j : I) :=
  if i=j then (0,0) else (P i i*P i j,P i j*P j j)

/-- **Ordered holds identify a heterogeneous walk and expose a homogeneous complement.**
Compare normalized finite transition tables. The first has strictly interior holding chances
and positive moves between all distinct sites. Agreement of the two hold rates for every
move forces a common scale for the diagonal. Either both tables coincide, or all old holds
have one value and every new hold is its complement. For a homogeneous diagonal the
complementary table obtained by scaling the off-diagonal entries has normalized rows and
exactly the original rates, so that ambiguity is genuine away from one half.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed transitions and loops, pp. 35–37. Vadhan composes transitions of a walk. The
common scale and complete homogeneous ambiguity for ordered hold reports are proved here. -/
theorem classify (P Q : I → I → ℝ) (o : I) (p : ∀ i, (∑ j, P i j) = 1)
    (q : ∀ i, (∑ j, Q i j) = 1) (hp : ∀ i, P i i ∈ Set.Ioo (0 : ℝ) 1)
    (move : ∀ i j, i ≠ j → 0 < P i j) :
    ((∀ i j,report P i j=report Q i j) →
      P=Q ∨ (∀ i,P i i=P o o ∧ Q i i=1-P o o) ∧
        ∀ i j,i≠j → Q i j=P o o*P i j/(1-P o o)) ∧
      (∀ h : ℝ,(∀ i,P i i=h) → let R := fun i j ↦ if i=j then 1-h else h*P i j/(1-h)
        (∀ i,(∑ j,R i j)=1) ∧ ∀ i j,report R i j=report P i j) := by
  classical
  have rest (T : I → I → ℝ) (norm : ∀ i,(∑ j,T i j)=1) i :
      (∑ j ∈ univ.erase i,T i j)=1-T i i := by
    have s := sum_erase_add univ (T i) (mem_univ i); linarith only [norm i,s]
  constructor
  · intro same
    have raw i j (ne : i≠j) : P i i*P i j=Q i i*Q i j ∧ P i j*P j j=Q i j*Q j j := by
      simpa [report,ne] using same i j
    have rel i : P o o*Q i i=Q o o*P i i := by
      by_cases ne : o=i; · subst i; ring
      obtain ⟨u,v⟩ := raw o i ne
      apply mul_left_cancel₀ (move o i ne).ne'; linear_combination Q i i*u-Q o o*v
    have sq i : P i i*(1-P i i)=Q i i*(1-Q i i) := by
      have e := sum_congr (s₁ := univ.erase i) rfl (fun j hj ↦ (raw i j (mem_erase.mp hj).1.symm).1)
      simpa only [← mul_sum,rest P p,rest Q q] using e
    have choices i : P i i=Q i i ∨ Q i i=1-P i i := by
      have z : (P i i-Q i i)*(Q i i-(1-P i i))=0 := by linear_combination -sq i
      exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
    by_cases root : P o o=Q o o
    · left; funext i j; have d : P i i=Q i i := by
        have h := rel i; rw [← root] at h; exact (mul_left_cancel₀ (hp o).1.ne' h).symm
      by_cases ij : i=j; · subst j; exact d
      have h := (raw i j ij).1; rw [← d] at h; exact mul_left_cancel₀ (hp i).1.ne' h
    · right; have base := (choices o).resolve_left root
      have diag i : P i i=P o o ∧ Q i i=1-P o o := by
        have h := rel i; rcases choices i with e|e
        · rw [← e] at h; exact (root (mul_right_cancel₀ (hp i).1.ne' h)).elim
        · rw [e,base] at h; constructor <;> nlinarith [e]
      refine ⟨diag,?_⟩; intro i j ij; have h := (raw i j ij).1; rw [(diag i).1,(diag i).2] at h
      apply (eq_div_iff (sub_pos.mpr (hp o).2).ne').mpr; linear_combination -h
  · intro h hom R; have nz : 1-h≠0 := by rw [← hom o]; exact (sub_pos.mpr (hp o).2).ne'
    constructor
    · intro i; rw [← sum_erase_add univ (R i) (mem_univ i)]
      have off j (hj : j∈univ.erase i) : R i j=h*P i j/(1-h) :=
        ite_eq_right (mem_erase.mp hj).1.symm
      rw [sum_congr rfl off,← sum_div,← mul_sum,rest P p,hom]; dsimp [R]; simp [nz]
    · intro i j; by_cases ij : i=j
      · simp [report,ij]
      · simp only [report,ite_eq_right ij,R,ite_true,hom,Prod.mk.injEq]
        constructor <;> field_simp [nz]

end MathlibExt.Probability.HoldOrderWalkIdentification
