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
# Calibrating three banks from majority outputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan discusses majority decisions after
independent repetitions. The heterogeneous banks and common affine calibration inverse are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ThreeBankMajorityGainRigidity

/-- **Affine reading of the sign majority of a mixed three-bank panel.** One
independent sign is selected from each bank, with signed biases $x,y,z$. Twice the
majority mean is $x+y+z-xyz$. The known factor two is included in the positive
instrument gain; the offset and gain are common to all panels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan describes voting over independent
repetitions. This readout with heterogeneous interchangeable bank members is defined here. -/
def panel (b g x y z : ℝ) := b+g*(x+y+z-x*y*z)

/-- **A mixed-panel table determines all three voter banks and the affine instrument.**
Fix two named distinct bias levels in each reference bank. No nonvanishing or
separation assumption is made on the rival levels. Equal tables identify the offset,
positive gain and every named bias in the three banks. The algebra allows real bias
levels; for actual signs use levels between minus and plus one. If the third bank is
fair throughout, the first two banks can change even with two distinct levels each.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan uses majority decisions for
independent repetitions. The blind affine calibration across mixed panels and the fair-bank
failure are derived here. -/
theorem identify {I J K : Type*} (x X : I → ℝ) (y Y : J → ℝ) (z Z : K → ℝ)
    (i i' : I) (j j' : J) (k k' : K) (b g B G : ℝ) (gain : 0 < g ∧ 0 < G)
    (sep : x i ≠ x i' ∧ y j ≠ y j' ∧ z k ≠ z k') :
    ((∀ u v w,panel b g (x u) (y v) (z w)=panel B G (X u) (Y v) (Z w)) ↔
      b=B ∧ g=G ∧ x=X ∧ y=Y ∧ z=Z) ∧
      (∀ u v : ℝ,panel 0 1 (u/2) (v/2) 0=panel 0 2 (u/4) (v/4) 0) := by
  obtain ⟨pg,pG⟩ := gain; obtain ⟨nx,ny,nz⟩ := sep
  refine ⟨?_,fun u v ↦ by dsimp [panel]; ring⟩; constructor
  · intro h
    let dx := x i-x i'; let dy := y j-y j'; let dz := z k-z k'
    let dX := X i-X i'; let dY := Y j-Y j'; let dZ := Z k-Z k'
    have triple : g*dx*dy*dz=G*dX*dY*dZ := by
      dsimp [panel] at h; dsimp [dx,dy,dz,dX,dY,dZ]
      linear_combination -h i j k+h i' j k+h i j' k+h i j k'
        -h i' j' k-h i' j k'-h i j' k'+h i' j' k'
    have live : G*dX*dY*dZ≠0 := triple ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero pg.ne'
      (sub_ne_zero.mpr nx)) (sub_ne_zero.mpr ny)) (sub_ne_zero.mpr nz)
    have LX : dX≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul live))
    have LY : dY≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul live)
    have LZ : dZ≠0 := right_ne_zero_of_mul live
    let r := g*dy*dz/(G*dY*dZ); let s := g*dx*dz/(G*dX*dZ); let t := g*dx*dy/(G*dX*dY)
    have eX u : X u=r*x u := by
      dsimp [r]; field_simp [pG.ne',LY,LZ]; dsimp [dy,dz,dY,dZ]; dsimp [panel] at h
      linear_combination h u j k-h u j' k-h u j k'+h u j' k'
    have eY v : Y v=s*y v := by
      dsimp [s]; field_simp [pG.ne',LX,LZ]; dsimp [dx,dz,dX,dZ]; dsimp [panel] at h
      linear_combination h i v k-h i' v k-h i v k'+h i' v k'
    have eZ w : Z w=t*z w := by
      dsimp [t]; field_simp [pG.ne',LX,LY]; dsimp [dx,dy,dX,dY]; dsimp [panel] at h
      linear_combination h i j w-h i' j w-h i j' w+h i' j' w
    have product : g=G*r*s*t := by
      apply mul_right_cancel₀
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr nx) (sub_ne_zero.mpr ny)) (sub_ne_zero.mpr nz))
      dsimp only [dx,dy,dz,dX,dY,dZ] at triple; simp only [eX,eY,eZ] at triple
      linear_combination triple
    have lin u v w : b+g*(x u+y v+z w)=B+G*(r*x u+s*y v+t*z w) := by
      have eq := h u v w; simp only [panel,eX,eY,eZ] at eq
      linear_combination eq+x u*y v*z w*product
    have ex : g=G*r := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr nx); linear_combination lin i j k-lin i' j k
    have ey : g=G*s := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ny); linear_combination lin i j k-lin i j' k
    have ez : g=G*t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr nz); linear_combination lin i j k-lin i j k'
    have rs := mul_left_cancel₀ pG.ne' (ey.symm.trans ex)
    have rt := mul_left_cancel₀ pG.ne' (ez.symm.trans ex)
    rw [rs,rt,ex] at product; have posR : 0<r := pos_of_mul_pos_right (ex ▸ pg) pG.le
    have one : r=1 := by
      have f : G*r*(r+1)*(r-1)=0 := by linear_combination -product
      exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (by positivity))
    have eq := lin i j k; rw [rs,rt,one] at eq; have equal : g=G := by simpa [one] using ex
    rw [equal] at eq
    refine ⟨by linarith, equal,funext fun u ↦ ?_,funext fun v ↦ ?_,funext fun w ↦ ?_⟩
    · simpa only [one,one_mul] using (eX u).symm
    · simpa only [rs,one,one_mul] using (eY v).symm
    · simpa only [rt,one,one_mul] using (eZ w).symm
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ _ _ _; rfl

end MathlibExt.Probability.ThreeBankMajorityGainRigidity
