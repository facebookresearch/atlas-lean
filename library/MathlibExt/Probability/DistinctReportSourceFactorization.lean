/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Reconstructing independent sources after discarding ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan considers independent finite samples. This
tie-censored ordered observation and the reconstruction test are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DistinctReportSourceFactorization
open Finset

/-- **Off-diagonal probabilities after censoring ties.** Both independent source laws
on the finite label set assign strictly positive probability to every label. Observe the
ordered pair conditional on distinct reports, not the discard rate. The retained mass $z$ is
positive, and the displayed table is normalized over distinct reports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan considers independent draws. This
observation after discarding equal labels is defined here. -/
def fits {I : Type*} [Fintype I] [DecidableEq I] (M : I → I → ℝ) (p q : I → ℝ) (z : ℝ) :=
  (∀ i,0 < p i ∧ 0 < q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ 0 < z ∧
    (∑ i,∑ j ∈ univ.erase i,M i j)=1 ∧ ∀ i j,i ≠ j → M i j=p i*q j/z

/-- **A third label completes every missing diagonal and identifies both sources.**
The observed law is conditional on distinct reports from two independent sources on a
finite label set, each assigning strictly positive probability to every label.
For each label choose two distinct auxiliary labels, neither equal to it. The completed
matrix has row and column sums proportional to the two labelled source laws. Its total is
the reciprocal of the retention probability. Checking the reconstructed candidates gives
a necessary and sufficient compatibility test. Two labels do not suffice, even if the two
unknown source laws coincide with each other within each experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan uses finite independent sampling. The
cross-ratio completion and two-source reconstruction are proved here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (M : I → I → ℝ) (a b : I → I)
    (ha : ∀ i, i ≠ a i) (hb : ∀ i, i ≠ b i) (diff : ∀ i, a i ≠ b i) :
    let T := fun i j ↦ if i=j then M i (a i)*M (b i) i/M (b i) (a i) else M i j
    let row := fun i ↦ ∑ j,T i j; let col := fun j ↦ ∑ i,T i j; let t := ∑ i,row i
    let P := fun i ↦ row i/t; let Q := fun j ↦ col j/t
    (∀ p q z,fits M p q z → (∀ i j,T i j=p i*q j/z) ∧ P=p ∧ Q=q ∧ 1/t=z) ∧
      ((∃ p q z,fits M p q z) ↔ fits M P Q (1/t)) ∧
      ∃ p q : Bool → ℝ,p ≠ q ∧ fits (fun _ _ ↦ 1/2) p p (3/8) ∧
        fits (fun _ _ ↦ 1/2) q q (1/2) := by
  classical
  intro T row col t P Q
  have unique p q z (f : fits M p q z) :
      (∀ i j,T i j=p i*q j/z) ∧ P=p ∧ Q=q ∧ 1/t=z := by
    obtain ⟨pos,sp,sq,pz,_,obs⟩ := f
    have cells i j : T i j=p i*q j/z := by
      dsimp only [T]; split_ifs with e
      · subst j; rw [obs _ _ (ha i),obs _ _ (hb i).symm,obs _ _ (diff i).symm]
        field_simp [(pos (b i)).1.ne',(pos (a i)).2.ne',pz.ne']
      · exact obs _ _ e
    have R i : row i=p i/z := by dsimp only [row]; simp_rw [cells,← sum_div,← mul_sum,sq,mul_one]
    have C j : col j=q j/z := by dsimp only [col]; simp_rw [cells,← sum_div,← sum_mul,sp,one_mul]
    have total : t=1/z := by dsimp only [t]; simp_rw [R,← sum_div,sp]
    refine ⟨cells,?_,?_,by rw [total,one_div_one_div]⟩
    · funext i; dsimp only [P]; rw [R,total]; field_simp
    · funext j; dsimp only [Q]; rw [C,total]; field_simp
  refine ⟨unique,⟨?_,fun f ↦ ⟨_,_,_,f⟩⟩,?_⟩
  · rintro ⟨p,q,z,f⟩; obtain ⟨_,h,k,l⟩ := unique p q z f; rwa [h,k,l]
  · let p := fun i : Bool ↦ if i then (1/4:ℝ) else 3/4
    let q := fun _ : Bool ↦ (1/2:ℝ)
    refine ⟨p,q,fun h ↦ ?_,?_,?_⟩
    · have h' := congrFun h true; norm_num [p,q] at h'
    all_goals have U : (univ : Finset Bool)={false,true} := by decide
    all_goals refine ⟨?_,?_,?_,by norm_num,?_,?_⟩
    all_goals first | (intro i j ne; cases i <;> cases j <;> norm_num [p,q] at *) |
      (intro i; cases i <;> norm_num [p,q]) | norm_num [p,q,Fintype.sum_bool,U]

end MathlibExt.Probability.DistinctReportSourceFactorization
