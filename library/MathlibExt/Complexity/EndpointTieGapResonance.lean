/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Equal endpoint masses leave exactly one resonance in an outside-in tie survey.**
On levels zero through $2k+1$, $k\ge1$, the two endpoints have equal positive mass, not
necessarily known. For each separation from $k+1$ through $2k+1$ record the raw mass of
an increasing iid pair and the signed excess when a fresh third draw hits its lower rather
than its upper endpoint. Write $x_i,y_i$ for the masses $i$ steps inward from the two ends.
Suppose $x_i+y_i$ never equals the common endpoint mass at $0<i<k$. All observed bins
identify the endpoints and every inward pair before $k$. The last two masses are then
identified individually unless their sum equals the endpoint mass. At that equality only
the sum is visible and *every* positive split fits. The comparison even permits signed
interior weights and does not use total normalization. No gap smaller than $k+1$ is read.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The endpoint-tie resonance for large score gaps is derived here. -/
theorem endpoint_tie_gap_resonance (k : ℕ) (size : 0 < k) (x y X Y : ℕ → ℝ)
    (ends : x 0 = y 0 ∧ X 0 = Y 0) (pos : 0 < x 0 ∧ 0 < X 0)
    (before : ∀ i, 0 < i → i < k → x i + y i ≠ x 0) :
    let scan := fun (x y : ℕ → ℝ) j => (∑ i ∈ range (j+1),x i*y (j-i),
      ∑ i ∈ range (j+1),x i*y (j-i)*(x i-y (j-i)))
    (∀ j≤k,scan x y j=scan X Y j) ↔ (∀ i<k,x i=X i ∧ y i=Y i) ∧
      ((x k=X k ∧ y k=Y k) ∨ (x k+y k=x 0 ∧ X k+Y k=x 0)) := by
  intro scan
  have peel (j : ℕ) (old : ∀ i<j+1,x i=X i ∧ y i=Y i) :
      scan x y (j+1)=scan X Y (j+1) ↔ x (j+1)+y (j+1)=X (j+1)+Y (j+1) ∧
        (x (j+1)=X (j+1) ∨ x (j+1)+y (j+1)=x 0) := by
    have e := old 0 (by omega); have yl := ends.1.symm; have zr := ends.2.symm.trans e.1.symm
    have cut (f : ℝ → ℝ → ℝ) :
        (∑ i ∈ range (j+1+1),f (x i) (y (j+1-i)))-(∑ i ∈ range (j+1+1),f (X i) (Y (j+1-i)))=
          f (x 0) (y (j+1))+f (x (j+1)) (x 0)-f (x 0) (Y (j+1))-f (X (j+1)) (x 0) := by
      have mid := sum_congr (s₁:=range j) rfl fun i hi =>
        show f (x (i+1)) (y (j+1-(i+1)))=f (X (i+1)) (Y (j+1-(i+1))) by
          have h := mem_range.mp hi; rw [(old _ (by omega : i+1<j+1)).1,(old _ (by omega)).2]
      let f1 := fun i => f (x i) (y (j+1-i)); let f2 := fun i => f (X i) (Y (j+1-i))
      change (∑ i ∈ range (j+1+1),f1 i)-(∑ i ∈ range (j+1+1),f2 i)=_
      rw [sum_range_succ f1,sum_range_succ f2,sum_range_succ' f1,sum_range_succ' f2]
      dsimp only [f1,f2]; rw [mid,Nat.sub_self,Nat.sub_zero,yl,zr,←e.1]; ring
    have a := cut (fun p q => p*q); have b := cut (fun p q => p*q*(p-q))
    dsimp only [scan]; simp only [Prod.mk.injEq]; constructor
    · rintro ⟨p,q⟩; rw [p,sub_self] at a; rw [q,sub_self] at b
      have s : x (j+1)+y (j+1)=X (j+1)+Y (j+1) := by
        apply mul_left_cancel₀ pos.1.ne'; linear_combination -a
      have z : (x (j+1)-X (j+1))*(x (j+1)+y (j+1)-x 0)=0 := by
        apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) pos.1).ne'
        linear_combination -b+(x 0)*(x (j+1)-X (j+1)+Y (j+1)+y (j+1)-x 0)*s
      exact ⟨s,(mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp⟩
    · rintro ⟨s,e|e⟩
      · have sy : y (j+1)=Y (j+1) := by linarith only [s,e]
        rw [e,sy] at a b
        exact ⟨by linear_combination a,by linear_combination b⟩
      · have t : X (j+1)+Y (j+1)=x 0 := s.symm.trans e
        exact ⟨by linear_combination a+(x 0)*s,by linear_combination b+
          (x 0)*(x (j+1)-y (j+1))*e-(x 0)*(X (j+1)-Y (j+1))*t⟩
  constructor
  · intro h; have old i : i<k → x i=X i ∧ y i=Y i := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro ik; cases i with
        | zero =>
          have a : x 0*x 0=X 0*X 0 := by
            simpa [scan,←ends.1,←ends.2] using congrArg Prod.fst (h 0 (Nat.zero_le _))
          have sq : (x 0)^2=(X 0)^2 := by linear_combination a
          have z := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn pos.1.le pos.2.le sq
          exact ⟨z,ends.1.symm.trans (z.trans ends.2)⟩
        | succ j =>
          have a := (peel j (fun i hi => ih i hi (by omega))).mp (h _ ik.le)
          have xeq := a.2.resolve_right (before _ (by omega) ik)
          exact ⟨xeq,by linarith only [a.1,xeq]⟩
    refine ⟨old,?_⟩; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
    have a := (peel j old).mp (h _ le_rfl); rcases a.2 with e|e
    · exact Or.inl ⟨e,by linarith only [a.1,e]⟩
    · exact Or.inr ⟨e,a.1.symm.trans e⟩
  · rintro ⟨old,last⟩ j jk; rcases lt_or_eq_of_le jk with lt|rfl
    · dsimp only [scan]; congr 1 <;> apply sum_congr rfl <;> intro i hi <;>
        have h := mem_range.mp hi <;> rw [(old _ (by omega : i<k)).1,(old _ (by omega : j-i<k)).2]
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'; apply (peel l old).mpr
      rcases last with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨by rw [a,b],Or.inl a⟩
      · exact ⟨a.trans b.symm,Or.inr a⟩

end MathlibExt.Probability
