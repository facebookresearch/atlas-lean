/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Moving buckets between two merge surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan studies the second frequency moment. Its increment under a cross-bank merge is
used only through floor-cancelling contrasts.
-/

@[expose] public section
namespace MathlibExt.Probability.MigratingBucketMergeCalibration

/-- **Four-cell contrast of the cross-bank bucket merge increment.**
Subtract a baseline on each axis using loads $u,v$. After dividing the
second-moment increment by two the raw meter is the product of its loads.
Any additive row or column floor, fixed within this survey, cancels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan measures a stream's second frequency moment. Here the probes merge one bucket
from each of two banks and retain only rectangular contrasts. -/
noncomputable def probe (x y u v : ℝ) := x*y-u*y-x*v+u*v

/-- **Migration links the two independent affine load calibrations at the moved loads.**
There are fixed left and right banks and a third set of named buckets moved
from left to right between two surveys. Both stationary banks contain a
reference load distinct from a designated baseline. All cross-bank contrasts
are taken against those baselines. For real loads, two fits agree exactly
when one affine map applies on the stationary left, one with reciprocal slope
on the stationary right, and both agree at every mover. Two unequal mover
loads force a common translation or a common reflection with translation.
With one common mover load every nonzero left slope is possible when the
intercepts center the maps at that load. No meter floor is shared across surveys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan's frequency statistic supplies the merge increment. The need for two distinct
migrating loads comes from the different affine scales of the two stationary banks. -/
theorem calibrate {I J K : Type*} (x X : I → ℝ) (y Y : J → ℝ) (z Z : K → ℝ)
    (a b : I) (c d : J) (span : x b ≠ x a ∧ y d ≠ y c) :
    let fit := fun (X : I → ℝ) (Y : J → ℝ) (Z : K → ℝ) ↦
      (∀ i j,probe (x i) (y j) (x a) (y c)=probe (X i) (Y j) (X a) (Y c)) ∧
      (∀ k j,probe (z k) (y j) (x a) (y c)=probe (Z k) (Y j) (X a) (Y c)) ∧
      ∀ i k,probe (x i) (z k) (x a) (y c)=probe (X i) (Z k) (X a) (Y c)
    (fit X Y Z ↔ ∃ s t u v : ℝ,s*t=1 ∧ (∀ i,X i=s*x i+u) ∧
      (∀ j,Y j=t*y j+v) ∧ ∀ k,Z k=s*z k+u ∧ Z k=t*z k+v) ∧
    (∀ s t u v : ℝ,s*t=1 → (∀ k,s*z k+u=t*z k+v) → ∀ k l,z k≠z l →
      (s=1 ∨ s= -1) ∧ s=t ∧ u=v) ∧
    ∀ w s : ℝ,s≠0 → (∀ k,z k=w) → fit (fun i ↦ s*(x i-w)) (fun j ↦ (y j-w)/s) (fun _ ↦ 0) := by
  intro fit; have fact (x y u v : ℝ) : probe x y u v=(x-u)*(y-v) := by unfold probe; ring
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨xy,zy,xz⟩; simp only [fact] at xy zy xz
    let p := X b-X a; let q := Y d-Y c; let P := x b-x a; let Q := y d-y c
    have e : P*Q=p*q := xy b d
    have nz : p*q≠0 := e ▸ mul_ne_zero (sub_ne_zero.mpr span.1) (sub_ne_zero.mpr span.2)
    have np := left_ne_zero_of_mul nz; have nq := right_ne_zero_of_mul nz
    refine ⟨Q/q,P/p,X a-Q/q*x a,Y c-P/p*y c,?_,?_,?_,?_⟩
    · field_simp [np,nq]; linear_combination e
    · intro i; have h := xy i d; change (x i-x a)*Q=(X i-X a)*q at h
      field_simp [nq]; linear_combination -h
    · intro j; have h := xy b j; change P*(y j-y c)=p*(Y j-Y c) at h
      field_simp [np]; linear_combination -h
    · intro k; have h := zy k d; have l := xz b k
      change (z k-x a)*Q=(Z k-X a)*q at h; change P*(z k-y c)=p*(Z k-Y c) at l
      exact ⟨by field_simp [nq]; linear_combination -h,by field_simp [np]; linear_combination -l⟩
  · rintro ⟨s,t,u,v,st,L,R,M⟩
    have eq (i j : ℝ) : probe i j (x a) (y c)=probe (s*i+u) (t*j+v) (s*x a+u) (t*y c+v) := by
      unfold probe; linear_combination -(i-x a)*(j-y c)*st
    exact ⟨fun i j ↦ by rw [L,R,L,R]; apply eq,fun k j ↦ by rw [(M k).1,R,L,R]; apply eq,
      fun i k ↦ by rw [L,(M k).2,L,R]; apply eq⟩
  · intro s t u v st h k l ne
    have a : s=t := by apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination h k-h l
    have v' : u=v := by rw [a] at h; linarith only [h k]
    refine ⟨?_,a,v'⟩
    rw [←a] at st
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination st : s^2=(1:ℝ)^2)
  · intro w s ns all
    dsimp only [fit]; simp only [fact,all]; constructor
    · intro i j; field_simp [ns]; ring
    · constructor <;> intro i j <;> field_simp [ns] <;> ring

end MathlibExt.Probability.MigratingBucketMergeCalibration
