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

namespace InformationTheory
open Finset

/-- **A random secant recovers a regression slope and its residual variance.**
Take a finite centered table of at least two distinct design coordinates, with no repetitions,
and centered responses. Draw an ordered pair with probability proportional to its squared
horizontal separation. Its secant slope
has mean equal to the least-squares slope. Its variance is the residual sum of squares
divided by the horizontal sum of squares. The same pair distribution works for every
response column, without a noise law. More generally the second mixed moment of two secants
using the same ordered pair equals the inner product of their centered response columns
divided by that design sum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear estimation with squared loss).
Proved here: the squared-gap sampling law and its secant moment identities.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem squared_gap_secant_design {I : Type*} [Fintype I] (x : I → ℝ)
    (inj : Function.Injective x) (cx : ∑ i, x i = 0) (pos : 0 < ∑ i, (x i) ^ 2) :
    let A := ∑ i,(x i)^2; let N : ℝ := Fintype.card I
    let P := fun i j => (x i-x j)^2/(2*N*A)
    let slope := fun (y : I → ℝ) i j => (y i-y j)/(x i-x j)
    let beta := fun (y : I → ℝ) => (∑ i,x i*y i)/A
    let E := fun (f : I → I → ℝ) => ∑ i,∑ j,P i j*f i j
    (∀ i j,0≤P i j) ∧ (∑ i,∑ j,P i j)=1 ∧
      (∀ y : I → ℝ,(∑ i,y i)=0 → E (slope y)=beta y ∧
        E (fun i j => (slope y i j-beta y)^2)=(∑ i,(y i-beta y*x i)^2)/A) ∧
      ∀ y z : I → ℝ,(∑ i,y i)=0 → (∑ i,z i)=0 →
        E (fun i j => slope y i j*slope z i j)=(∑ i,y i*z i)/A := by
  classical
  intro A N P slope beta E
  have nz : 0<N := by
    by_contra! no; have emp : Fintype.card I=0 := by
      dsimp only [N] at no; exact_mod_cast le_antisymm no (Nat.cast_nonneg _)
    have := Fintype.card_eq_zero_iff.mp emp; simp at pos
  have pairs (y z : I → ℝ) (cy : (∑ i,y i)=0) (cz : (∑ i,z i)=0) :
      (∑ i,∑ j,(y i-y j)*(z i-z j))=2*N*∑ i,y i*z i := by
    have row i j : (y i-y j)*(z i-z j)=y i*z i+y j*z j-y i*z j-z i*y j := by ring
    simp only [row,sum_sub_distrib,sum_add_distrib,←mul_sum,cy,cz,mul_zero,sum_const,
      card_univ,nsmul_eq_mul]; dsimp only [N]; ring_nf
    have move i : y i*(Fintype.card I:ℝ)*z i=(Fintype.card I:ℝ)*(y i*z i) := by ring
    simp_rw [move,←mul_sum]; ring
  have first (y : I → ℝ) (cy : (∑ i,y i)=0) : E (slope y)=beta y := by
    have row i j : P i j*slope y i j=(x i-x j)*(y i-y j)/(2*N*A) := by
      by_cases h : i=j
      · simp [h,P,slope]
      · dsimp only [P,slope]; field_simp [sub_ne_zero.mpr (inj.ne h),nz.ne',pos.ne']
    dsimp only [E,beta]; simp_rw [row,←sum_div,pairs x y cx cy]; field_simp
  have joint (y z : I → ℝ) (cy : (∑ i,y i)=0) (cz : (∑ i,z i)=0) :
      E (fun i j => slope y i j*slope z i j)=(∑ i,y i*z i)/A := by
    have row i j : P i j*(slope y i j*slope z i j)=(y i-y j)*(z i-z j)/(2*N*A) := by
      by_cases h : i=j
      · simp [h,P,slope]
      · dsimp only [P,slope]; field_simp [sub_ne_zero.mpr (inj.ne h),nz.ne',pos.ne']
    dsimp only [E]; simp_rw [row,←sum_div,pairs y z cy cz]; field_simp
  have mass : (∑ i,∑ j,P i j)=1 := by
    dsimp only [P]; simp_rw [pow_two,←sum_div,pairs x x cx cx]; change (2*N*(_))/(2*N*A)=1
    have e : (∑ i,x i*x i)=A := by simp [A,pow_two]
    rw [e]; field_simp [show A≠0 from pos.ne']
  refine ⟨fun i j => div_nonneg (sq_nonneg _) (by positivity),mass,?_,joint⟩
  intro y cy; refine ⟨first y cy,?_⟩
  let t := beta y; let z := fun i => y i-t*x i
  have cz : (∑ i,z i)=0 := by simp [z,sum_sub_distrib,←mul_sum,cx,cy]
  have row i j : P i j*(slope y i j-t)^2=P i j*(slope z i j*slope z i j) := by
    by_cases h : i=j
    · simp [h,P]
    · have e : slope z i j=slope y i j-t := by
        dsimp only [z,slope]; field_simp [sub_ne_zero.mpr (inj.ne h)]; ring
      rw [e,pow_two]
  dsimp only [E]; change (∑ i,∑ j,P i j*(slope y i j-t)^2)=(∑ i,(z i)^2)/A
  simp_rw [row]; simpa only [pow_two] using joint z z cz cz

end InformationTheory
