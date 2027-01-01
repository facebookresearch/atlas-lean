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
# Calibrating two banks from tensor-return probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, independent walks on a tensor graph, p. 107. Vadhan describes independent component walks on
tensor graphs. The two-lag masked return-table inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CrossBankLagReturnFloor

/-- **Calibrated simultaneous returns of independent binary walk components.**
For a symmetric binary chain the $k$-step home probability is $(1+x^k)/2$ where
$x$ is its nonconstant mode. Absorb the common factor $1/4$ into the positive
instrument gain. At each chosen lag the device has its own floor and gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, independent walks on a tensor graph, p. 107. Vadhan interprets a tensor-graph step as
independent component steps. The two-bank simultaneous-return instrument is defined here. -/
def report (x y g f : ℝ) (k : ℕ) := f+g*(1+x^k)*(1+y^k)

private theorem proportional {I J : Type*} (x X : I → ℝ) (y Y : J → ℝ) (o : I) (a b : J)
    (g G f F : ℝ) (pg : g ≠ 0) (live : x o ≠ 0) (sep : y a ≠ y b)
    (obs : ∀ i j, f + g * x i * y j = F + G * X i * Y j) : ∃ t : ℝ,t≠0 ∧ ∀ i,X i = t * x i := by
  have e i : (g*(y a-y b))*x i=(G*(Y a-Y b))*X i := by linear_combination obs i a-obs i b
  have nz : G*(Y a-Y b)≠0 := by
    intro z; have h := e o; rw [z,zero_mul] at h
    exact mul_ne_zero (mul_ne_zero pg (sub_ne_zero.mpr sep)) live h
  refine ⟨g*(y a-y b)/(G*(Y a-Y b)),div_ne_zero (mul_ne_zero pg (sub_ne_zero.mpr sep)) nz,?_⟩
  intro i; rw [div_mul_eq_mul_div]; apply (eq_div_iff nz).mpr; linear_combination -(e i)

private theorem removeScale {I : Type*} (x X : I → ℝ) (a b c : I)
    (ab : x a ≠ x b) (bc : x b ≠ x c) (ac : x a ≠ x c)
    (u v : ℝ) (nu : u ≠ 0) (one : ∀ i, 1 + X i = u * (1 + x i))
    (two : ∀ i, 1 + (X i) ^ 2 = v * (1 + (x i) ^ 2)) : x = X := by
  have shift i : X i=u*x i+(u-1) := by linear_combination one i
  have sec i j (ne : x i≠x j) : (u^2-v)*(x i+x j)+2*u*(u-1)=0 := by
    have h := two i; have k := two j; rw [shift] at h k
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination h-k
  have e := sec a b ab; have h := sec a c ac
  have z : (u^2-v)*(x b-x c)=0 := by linear_combination e-h
  have coeff := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr bc)
  rw [coeff,zero_mul,zero_add] at e
  have scale := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) nu))
  funext i; simpa only [scale,one_mul,sub_self,add_zero] using (shift i).symm

/-- **Two separately calibrated tensor-return tables determine all named modes.**
Each reference bank has three distinct positive mode values; all reference
modes are in $(0,1)$. The reference gains at both lags are nonzero. Only joint home events are seen
at lags one and two, not separate coordinate returns. Equality of all reports forces both mode banks
and both pairs of instrument parameters to agree. A single-lag arm, in contrast, allows the
displayed reciprocal change of normalized return factors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, independent walks on a tensor graph, p. 107. Vadhan describes tensor walks with independent
coordinates. The joint-only inverse with two unknown register calibrations is derived here. -/
theorem identify {I J : Type*} (x X : I → ℝ) (y Y : J → ℝ) (a b c : I) (i j k : J)
    (px : ∀ s, x s ∈ Set.Ioo (0 : ℝ) 1) (py : ∀ s, y s ∈ Set.Ioo (0 : ℝ) 1)
    (xs : x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c) (ys : y i ≠ y j ∧ y j ≠ y k ∧ y i ≠ y k)
    (g G h H f F l L : ℝ) (gain : g ≠ 0 ∧ h ≠ 0) :
    ((∀ u v,report (x u) (y v) g f 1=report (X u) (Y v) G F 1 ∧
      report (x u) (y v) h l 2=report (X u) (Y v) H L 2) ↔
      x=X ∧ y=Y ∧ g=G ∧ f=F ∧ h=H ∧ l=L) ∧
      ∀ s : ℝ,s≠0 → ∀ u v,report (s*(1+x u)-1) ((1+y v)/s-1) g f 1=report (x u) (y v) g f 1 := by
  constructor
  · constructor
    · intro obs; have one u v := (obs u v).1; have two u v := (obs u v).2
      simp only [report,pow_one] at one two
      have sx : 1+(x a)^2≠1+(x b)^2 := fun e ↦
        xs.1 ((pow_left_inj₀ (px a).1.le (px b).1.le (by decide : 2≠0)).mp (add_left_cancel e))
      have sy : 1+(y i)^2≠1+(y j)^2 := fun e ↦
        ys.1 ((pow_left_inj₀ (py i).1.le (py j).1.le (by decide : 2≠0)).mp (add_left_cancel e))
      obtain ⟨t,nt,tx⟩ := proportional _ _ _ _ a i j g G f F gain.1
        (by linarith [(px a).1]) (fun e ↦ ys.1 (add_left_cancel e)) one
      obtain ⟨v,_,vx⟩ := proportional _ _ _ _ a i j h H l L gain.2 (by positivity) sy two
      have eqx := removeScale x X a b c xs.1 xs.2.1 xs.2.2 t v nt tx vx
      have swap1 m n : f+g*(1+y m)*(1+x n)=F+G*(1+Y m)*(1+X n) := by linear_combination one n m
      have swap2 m n : l+h*(1+y m^2)*(1+x n^2)=L+H*(1+Y m^2)*(1+X n^2) := by
        linear_combination two n m
      obtain ⟨t,nt,ty⟩ := proportional _ _ _ _ i a b g G f F gain.1
        (by linarith [(py i).1]) (fun e ↦ xs.1 (add_left_cancel e)) swap1
      obtain ⟨v,_,vy⟩ := proportional _ _ _ _ i a b h H l L gain.2 (by positivity) sx swap2
      have eqy := removeScale y Y i j k ys.1 ys.2.1 ys.2.2 t v nt ty vy
      subst X; subst Y
      have gg : g=G := by
        apply mul_right_cancel₀ (mul_ne_zero (by linarith [(px a).1] : 1+x a≠0)
          (sub_ne_zero.mpr ys.1))
        linear_combination one a i-one a j
      have hh : h=H := by
        apply mul_right_cancel₀ (mul_ne_zero (by positivity : 1+x a^2≠0)
          (sub_ne_zero.mpr sy))
        linear_combination two a i-two a j
      subst G; subst H
      exact ⟨rfl,rfl,rfl,by linarith only [one a i],rfl,by linarith only [two a i]⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _; exact ⟨rfl,rfl⟩
  · intro s nz u v; dsimp [report]; field_simp; ring

end MathlibExt.Probability.CrossBankLagReturnFloor
