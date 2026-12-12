/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace InformationTheory
open Complex

/-- **Identification of a Poisson intensity from a wrapped count.**
Only the remainder of a Poisson count modulo $m$ is reported. For an $m$th root of unity
$w$ with $\Re w<1$, the complex mean of $w$ raised to the reported count equals
$\exp(r(w-1))$. Its modulus identifies the intensity: $r=-\log|\mathbb E w^{X\bmod m}|/
(1-\Re w)$. Two rates with the same wrapped signature must coincide, regardless of phase
aliasing. For rates at most $R$, the difference of the signatures controls rate error
with constant $e^{R(1-\Re w)}/(1-\Re w)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson observations at a given intensity).
Proved here: the wrapped signature, inverse map and finite-range stability bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem wrapped_count_rate_signature (m : ℕ) (w : ℂ) (root : w ^ m = 1)
    (nontriv : w.re < 1) :
    let S := fun r : ℝ => ∑' j : ℕ, (Real.exp (-r):ℂ)*(r:ℂ)^j/(j.factorial:ℂ)*w^(j%m)
    let c := 1-w.re
    (∀ r : ℝ, S r=Complex.exp ((r:ℂ)*(w-1)) ∧ -Real.log ‖S r‖/c=r) ∧
      (∀ a b : ℝ, S a=S b ↔ a=b) ∧ ∀ a b R : ℝ, a≤R → b≤R →
        |a-b|≤Real.exp (R*c)/c*‖S a-S b‖ := by
  intro S c
  have cp : 0<c := sub_pos.mpr nontriv
  have pw j : w^(j%m)=w^j := by
    calc
      _ = w^(j%m)*(w^m)^(j/m) := by rw [root,one_pow,mul_one]
      _ = w^j := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  have form r : S r=Complex.exp ((r:ℂ)*(w-1)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*w)).mul_left (Real.exp (-r):ℂ)
    dsimp only [S]; convert h.tsum_eq using 1
    · congr 1; funext j; rw [pw,mul_pow]; ring
    · rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,←Complex.exp_add]; congr 1; push_cast; ring
  have size r : ‖S r‖=Real.exp (-r*c) := by
    rw [form,Complex.norm_exp]; congr 1; simp [Complex.mul_re,c]; ring
  have inverse r : -Real.log ‖S r‖/c=r := by rw [size,Real.log_exp]; field_simp [cp.ne']
  have bound a b R (ha : a≤R) (hb : b≤R) (le : a≤b) :
      b-a≤Real.exp (R*c)/c*‖S a-S b‖ := by
    have slope := Real.add_one_le_exp ((b-a)*c)
    have scale := mul_le_mul_of_nonneg_right slope (Real.exp_pos (-b*c)).le
    rw [←Real.exp_add,show (b-a)*c+ -b*c= -a*c by ring] at scale
    have low : Real.exp (-(R*c)) ≤ Real.exp (-b*c) := Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hb cp.le])
    have n := norm_sub_norm_le (S a) (S b); rw [size,size] at n
    have h : (b-a)*c*Real.exp (-(R*c))≤‖S a-S b‖ := by
      nlinarith only [scale,n,mul_le_mul_of_nonneg_left low (mul_nonneg (sub_nonneg.mpr le) cp.le)]
    have g := mul_le_mul_of_nonneg_right h (Real.exp_pos (R*c)).le
    rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add,neg_add_cancel,
      Real.exp_zero,mul_one] at g
    calc
      b-a ≤ (‖S a-S b‖*Real.exp (R*c))/c := (le_div_iff₀ cp).mpr g
      _ = _ := by ring
  refine ⟨fun r => ⟨form r,inverse r⟩,?_,?_⟩
  · intro a b; constructor
    · intro eq; rw [←inverse a,eq,inverse b]
    · rintro rfl; rfl
  · intro a b R ha hb; rcases le_total a b with le|le
    · rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]; exact bound a b R ha hb le
    · rw [abs_of_nonneg (sub_nonneg.mpr le),norm_sub_rev (S a) (S b)]; exact bound b a R hb ha le

end InformationTheory
