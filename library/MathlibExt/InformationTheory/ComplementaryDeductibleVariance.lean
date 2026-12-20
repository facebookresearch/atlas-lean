/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Complementary deductibles minimize the variance of combined excess payments.**
Two independent unit-uniform losses pay only their excess above a deductible. Write $x,y\in[0,1]$
for one minus the two deductibles, both deductibles lying in $[0,1]$. Keep the total expected payout
at $q/2$, with
$1/2<q<1$. The least variance of the total is attained exactly when the deductibles sum
to one, not when they are equal. The two coverage heights are then
$(1\pm\sqrt{2q-1})/2$, in either order. The result gives the exact excess variance at
any other feasible pair.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform readings).
Proved here: the individual payout moments, variance penalty and optimal pair of deductibles.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem complementary_deductible_variance (q : ℝ) (hq : q ∈ Ioo (1 / 2 : ℝ) 1) :
    let E := fun (j : ℕ) (x : ℝ) => ∫ u in (0:ℝ)..1,(max 0 (u-(1-x)))^j
    let V := fun x y : ℝ => E 2 x-(E 1 x)^2+(E 2 y-(E 1 y)^2)
    let z := sqrt (2*q-1); let l := (1-z)/2; let h := (1+z)/2
    (∀ x∈Icc (0:ℝ) 1,E 1 x=x^2/2 ∧ E 2 x=x^3/3) ∧
      l∈Icc (0:ℝ) 1 ∧ h∈Icc (0:ℝ) 1 ∧ E 1 l+E 1 h=q/2 ∧
      ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,E 1 x+E 1 y=q/2 →
        V x y-V l h=(x+y-1)^2*(3*(x+y)^2+2*(x+y)+1-6*q)/24 ∧
        V l h≤V x y ∧ (V x y=V l h ↔ (x=l ∧ y=h) ∨ (x=h ∧ y=l)) := by
  intro E V z l h
  have moment x (hx : x∈Icc (0:ℝ) 1) (j : ℕ) (pos : 0<j) : E j x=x^(j+1)/(j+1:ℝ) := by
    let a := 1-x; have l0 : 0≤a := sub_nonneg.mpr hx.2
    have l1 : a≤1 := by dsimp only [a]; linarith only [hx.1]
    let f := fun u : ℝ => (max 0 (u-a))^j; have cont : Continuous f := by dsimp only [f]; fun_prop
    have first : (∫ u in (0:ℝ)..a,f u)=0 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_]
      · simp
      · intro u hu; rw [uIcc_of_le l0] at hu; simp [f,max_eq_left (sub_nonpos.mpr hu.2),pos.ne']
    have second : (∫ u in a..1,f u)=∫ u in a..1,(u-a)^j := by
      apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le l1] at hu
      simp [f,max_eq_right (sub_nonneg.mpr hu.1)]
    change (∫ u in (0:ℝ)..1,f u)=_; rw [←intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 a) (cont.intervalIntegrable a 1),first,zero_add,second]
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u^j) a,integral_pow]; simp [a]
  have mom x (hx : x∈Icc (0:ℝ) 1) :=
    And.intro (moment x hx 1 (by decide)) (moment x hx 2 (by decide))
  have sq : z^2=2*q-1 := sq_sqrt (by linarith only [hq.1]); have zp : 0≤z := sqrt_nonneg _
  have zu : z<1 := (sq_lt_sq₀ zp (by norm_num)).mp (by nlinarith only [sq,hq.2])
  have bounds : l∈Icc (0:ℝ) 1 ∧ h∈Icc (0:ℝ) 1 := by dsimp only [l,h]; exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have law x (hx : x∈Icc (0:ℝ) 1) : E 1 x=x^2/2 ∧ E 2 x=x^3/3 := by
    have z := mom x hx; norm_num at z; exact z
  have sum : l+h=1 := by dsimp only [l,h]; ring
  have energy : l^2+h^2=q := by dsimp only [l,h]; nlinarith only [sq]
  have poly x y : x^2+y^2=q → x^3/3-(x^2/2)^2+(y^3/3-(y^2/2)^2)=
      (x+y)^4/8-(x+y)^3/6-q*(x+y)^2/4+q*(x+y)/2-q^2/8 := by intro e; rw [←e]; ring
  refine ⟨law,bounds.1,bounds.2,by rw [(law _ bounds.1).1,(law _ bounds.2).1]; linarith,?_⟩
  intro x hx y hy cost; rw [(law _ hx).1,(law _ hy).1] at cost
  have feasible : x^2+y^2=q := by linarith only [cost]
  have gap : V x y-V l h=(x+y-1)^2*(3*(x+y)^2+2*(x+y)+1-6*q)/24 := by
    dsimp only [V]; rw [(law _ hx).1,(law _ hx).2,(law _ hy).1,(law _ hy).2,
      (law _ bounds.1).1,(law _ bounds.1).2,(law _ bounds.2).1,(law _ bounds.2).2,
      poly x y feasible,poly l h energy,sum]; ring
  have fac : 0<3*(x+y)^2+2*(x+y)+1-6*q := by
    nlinarith only [feasible,mul_nonneg hx.1 hy.1,mul_nonneg hx.1 (sub_nonneg.mpr hx.2),
      mul_nonneg hy.1 (sub_nonneg.mpr hy.2),hq.2]
  have ge : 0≤V x y-V l h := gap ▸ div_nonneg (mul_nonneg (sq_nonneg _) fac.le) (by norm_num)
  refine ⟨gap,sub_nonneg.mp ge,⟨?_,?_⟩⟩
  · intro eq; rw [eq,sub_self] at gap; have zero : (x+y-1)^2=0 := by
      have zprod := (div_eq_zero_iff.mp gap.symm).resolve_right (by norm_num)
      exact (mul_eq_zero.mp zprod).resolve_right fac.ne'
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
    have roots : (x-l)*(x-h)=0 := by linear_combination (feasible-energy)/2+(x-y-l-h)*(e-sum)/2
    rcases mul_eq_zero.mp roots with a|b
    · exact Or.inl ⟨sub_eq_zero.mp a,by linarith only [a,e,sum]⟩
    · exact Or.inr ⟨sub_eq_zero.mp b,by linarith only [b,e,sum]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> dsimp only [V]; ring

end InformationTheory
