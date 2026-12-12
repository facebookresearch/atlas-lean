/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Mixed cubic readings orient a skewed linear transition despite calibrated noise.**
The centred input and the joint error pair have finite support, with normalised product
weights between them; the input has nonzero third moment. A paired reading consists of the input
and its multiple by a nonzero coefficient of magnitude below one, each with additive error.
The error pair is independent of the input, is centered in both coordinates, and may be
internally dependent. Subtract its two mixed cubic moments from the observed ones. The
larger absolute corrected moment has the square on the input side. Their ordered ratio gives
the signed coefficient, and the corrected moments recover the input skew moment as well.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660 (a linear transition with additive innovations).
Proved here: cubic direction and coefficient recovery for a skewed input and a joint error pair.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem skew_autoregression_time_arrow {ι η : Type*} [Fintype ι] [Fintype η]
    (w x : ι → ℝ) (v u z : η → ℝ) (r : ℝ) (rn : r ≠ 0) (small : |r| < 1)
    (wn : ∑ i, w i = 1) (vn : ∑ j, v j = 1) (xc : ∑ i, w i * x i = 0)
    (uc : ∑ j, v j * u j = 0) (zc : ∑ j, v j * z j = 0) (skew : ∑ i, w i * x i ^ 3 ≠ 0) :
    let K := ∑ i,w i*x i^3
    let C := (∑ i,∑ j,w i*v j*(x i+u j)^2*(r*x i+z j))-(∑ j,v j*(u j^2*z j))
    let D := (∑ i,∑ j,w i*v j*(x i+u j)*(r*x i+z j)^2)-(∑ j,v j*(u j*z j^2))
    C=r*K ∧ D=r^2*K ∧ |D| < |C| ∧ D/C=r ∧ C^2/D=K ∧
      ∀ s k : ℝ, |s|<1 → (C=s*k ∧ D=s^2*k ↔ s=r ∧ k=K) ∧ ¬(D=s*k ∧ C=s^2*k) := by
  intro K C D
  let S := fun f : ι → η → ℝ => ∑ i,∑ j,w i*v j*f i j
  have sep (f : ι → ℝ) (g : η → ℝ) : S (fun i j => f i*g j)=(∑ i,w i*f i)*(∑ j,v j*g j) := by
    dsimp only [S]; rw [sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro j _; ring
  have add (f g : ι → η → ℝ) : S (fun i j => f i j+g i j)=S f+S g := by
    dsimp only [S]; simp_rw [mul_add,sum_add_distrib]
  have eqc : C=r*K := by
    have e : (∑ i,∑ j,w i*v j*(x i+u j)^2*(r*x i+z j))=S (fun i j =>
        (r*x i^3)*1+x i^2*(z j+2*r*u j)+x i*(2*u j*z j+r*u j^2)+1*(u j^2*z j)) := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    dsimp only [C]; rw [e,add,add,add,sep,sep,sep,sep]
    simp only [mul_one,wn,vn,one_mul,xc,zero_mul]
    have a : ∑ j,v j*(z j+2*r*u j)=0 := by
      simp_rw [mul_add,show ∀ j,v j*(2*r*u j)=2*r*(v j*u j) by
        intro j; ring]
      rw [sum_add_distrib,←mul_sum,uc,zc]; ring
    rw [a]; simp only [mul_zero,add_zero,add_sub_cancel_right]; dsimp only [K]; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have eqd : D=r^2*K := by
    have e : (∑ i,∑ j,w i*v j*(x i+u j)*(r*x i+z j)^2)=S (fun i j =>
        (r^2*x i^3)*1+x i^2*(2*r*z j+r^2*u j)+x i*(z j^2+2*r*u j*z j)+1*(u j*z j^2)) := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    dsimp only [D]; rw [e,add,add,add,sep,sep,sep,sep]
    simp only [mul_one,wn,vn,one_mul,xc,zero_mul]
    have a : ∑ j,v j*(2*r*z j+r^2*u j)=0 := by
      simp_rw [mul_add,show ∀ j,v j*(2*r*z j)=2*r*(v j*z j) by intro j; ring,
        show ∀ j,v j*(r^2*u j)=r^2*(v j*u j) by intro j; ring]
      rw [sum_add_distrib,←mul_sum,←mul_sum,zc,uc]; ring
    rw [a]; simp only [mul_zero,add_zero,add_sub_cancel_right]; dsimp only [K]; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have cn : C≠0 := eqc ▸ mul_ne_zero rn skew
  have step : D=r*C := by rw [eqc,eqd]; ring
  have strict : |D| < |C| := by
    rw [step,abs_mul]; simpa using mul_lt_mul_of_pos_right small (abs_pos.mpr cn)
  refine ⟨eqc,eqd,strict,(div_eq_iff cn).mpr step,?_,?_⟩
  · rw [eqc,eqd]; field_simp [rn,skew]
  · intro s k sp; constructor
    · constructor
      · rintro ⟨c,d⟩; have sr : s=r := mul_right_cancel₀ cn (by calc
          s*C=s^2*k := by rw [c]; ring
          _=r*C := d.symm.trans step)
        exact ⟨sr,mul_left_cancel₀ rn (by rw [←eqc,←sr]; exact c.symm)⟩
      · rintro ⟨rfl,rfl⟩; exact ⟨eqc,eqd⟩
    · rintro ⟨d,c⟩; have flip : C=s*D := by rw [d,c]; ring
      have rev : |C| ≤ |D| := by
        rw [flip,abs_mul]; simpa using mul_le_mul_of_nonneg_right sp.le (abs_nonneg D)
      exact strict.not_ge rev

end InformationTheory
