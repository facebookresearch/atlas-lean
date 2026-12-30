/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Depth and item calibration on revealed subsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional expectations under prefix decisions, pp. 59–60. Vadhan updates a conditional
score as decisions are fixed. The two depth-dependent distortions of its increments and their
slice obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CalibratedPrefixPotentialSlices
open Finset

/-- **A calibrated score increment for revealing one fresh item.** The original
score $f$ depends only on the finite subset already revealed. Revealing item
$i$ at depth $k$ multiplies the original change by $u_k$ and adds $s_k h_i$.
The gains, multipliers and site charges are arbitrary real numbers, including
zero. There is no assumed sign or monotonicity of the score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional expectations under prefix decisions, pp. 59–60. Vadhan compares conditional
scores as decisions are fixed. The transformation of a set-indexed score by depth and item is
defined here. -/
noncomputable def increment {I : Type*} [DecidableEq I] (f : Finset I → ℝ) (u s : ℕ → ℝ)
    (h : I → ℝ) (A : Finset I) (i : I) := u A.card*(f (insert i A)-f A)+s A.card*h i

private theorem slices {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (k : ℕ)
    (swap : ∀ A : Finset I,A.card=k → ∀ i∉A,∀ j∉A,v (insert i A)=v (insert j A))
    (A B : Finset I) (size : A.card=k+1) (other : B.card=k+1) : v A=v B := by
  classical
  by_cases eq : A=B
  · rw [eq]
  have first : ¬A⊆B := fun sub ↦ eq (eq_of_subset_of_card_le sub (by omega))
  have second : ¬B⊆A := fun sub ↦ eq (eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨i,ia,ib⟩ := not_subset.mp first; obtain ⟨j,jb,ja⟩ := not_subset.mp second
  let T := A.erase i; let C := insert j T
  have card : T.card=k := by dsimp only [T]; rw [card_erase_of_mem ia,size]; omega
  have ji : j∉T := fun z ↦ ja (mem_of_mem_erase z)
  have ci : C.card=k+1 := by rw [show C=insert j T by rfl,card_insert_of_notMem ji,card]
  have step : v A=v C := by
    simpa only [T,insert_erase ia,C] using swap T card i (notMem_erase i A) j ji
  have cut : C\B=(A\B).erase i := by ext t; simp [C,T]; grind
  have smaller : (C\B).card<(A\B).card := by
    rw [cut]; exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨ia,ib⟩)
  exact step.trans (slices v k swap C B ci other)
termination_by (A\B).card

/-- **A depth calibration integrates precisely when all its tilted slices are flat.**
On finite subsets of any ground type take an arbitrary real score, site charges
and two real sequences. At size $k+1$ tilt the score by the next change in its
gain and the sum of site charges by the next change in their multiplier. The
recalibrated increments come from one common score exactly when this combination
is constant on each nonempty size slice. Normalizing at the empty set gives the
explicit, unique score below, regardless of the constants chosen for empty slices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional expectations under prefix decisions, pp. 59–60. Vadhan updates conditional
scores on successive decisions. The slice criterion and normalized correction for the distorted
increments are proved here. -/
theorem potential {I : Type*} [DecidableEq I] (f : Finset I → ℝ) (u s : ℕ → ℝ) (h : I → ℝ) :
    let H := fun A : Finset I ↦ ∑ i∈A,h i
    let tilt := fun k A ↦ (u (k+1)-u k)*f A+(s (k+1)-s k)*H A
    let fit := fun F : Finset I → ℝ ↦ ∀ A i,i∉A → F (insert i A)-F A=increment f u s h A i
    let flat := fun v : ℕ → ℝ ↦ ∀ k A,A.card=k+1 → tilt k A=v k
    ((∃ F,fit F) ↔ ∃ v,flat v) ∧ ∀ v,flat v → ∀ F,
      (fit F ∧ F ∅=u 0*f ∅ ↔ ∀ A,F A=u A.card*f A+s A.card*H A-∑ k∈range A.card,v k) := by
  classical
  intro H tilt fit flat
  have enter A i (fresh : i∉A) : H (insert i A)=h i+H A := sum_insert fresh
  have construct v (hv : flat v) :
      fit (fun A ↦ u A.card*f A+s A.card*H A-∑ k∈range A.card,v k) := by
    intro A i fresh; have card := card_insert_of_notMem fresh; have e := hv A.card (insert i A) card
    dsimp only [increment,tilt] at *; rw [card,enter _ _ fresh,sum_range_succ]
    rw [enter _ _ fresh] at e
    linear_combination e
  constructor
  · constructor
    · rintro ⟨F,ok⟩
      have swap k A (size : A.card=k) i (ni : i∉A) j (nj : j∉A) :
          tilt k (insert i A)=tilt k (insert j A) := by
        by_cases ij : i=j
        · rw [ij]
        have e := ok A i ni; have d := ok A j nj
        have a := ok (insert i A) j (by simp [Ne.symm ij,nj])
        have b := ok (insert j A) i (by simp [ij,ni])
        simp only [increment,card_insert_of_notMem ni,card_insert_of_notMem nj,size,
          insert_comm j i] at e d a b
        dsimp only [tilt]; rw [enter _ _ ni,enter _ _ nj]; linear_combination e+a-d-b
      let v := fun k ↦ if e : ∃ A : Finset I,A.card=k+1 then tilt k e.choose else 0
      refine ⟨v,?_⟩; intro k A size; have e : ∃ A : Finset I,A.card=k+1 := ⟨A,size⟩
      dsimp only [v]; rw [dite_eq_left e]; exact slices _ _ (swap k) _ _ size e.choose_spec
    · rintro ⟨v,hv⟩; exact ⟨fun A ↦ u A.card*f A+s A.card*H A-∑ k∈range A.card,v k,construct v hv⟩
  · intro v hv F; let G := fun A ↦ u A.card*f A+s A.card*H A-∑ k∈range A.card,v k
    have base : G ∅=u 0*f ∅ := by simp [G,H]
    have good : fit G := construct v hv; constructor
    · rintro ⟨ok,root⟩ A; change F A=G A
      induction A using Finset.induction_on with
      | empty => exact root.trans base.symm
      | insert i A fresh ih => linarith only [ok A i fresh,good A i fresh,ih]
    · intro eq; have same : F=G := funext eq; rw [same]; exact ⟨good,base⟩

end MathlibExt.Combinatorics.CalibratedPrefixPotentialSlices
