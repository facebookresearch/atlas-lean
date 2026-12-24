/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

private lemma arrival_integral (j : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in Ioi 0, x^j*exp (-(r*x))) = (j.factorial : ℝ)/r^(j+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=(j:ℝ)+1) (by positivity) hr
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial] at h
  simp only [rpow_natCast] at h
  rw [rpow_add_one (by positivity : 1/r ≠ 0),rpow_natCast] at h
  rw [h,one_div,inv_pow]; field_simp; ring

/-- **Estimating a Poisson rate from its nth arrival under relative squared loss.**
The waiting time $T$ has Erlang shape $n\ge3$ and unknown positive rate $r$. Within the
scale-equivariant family $c/T$, the unique best multiplier for squared relative error is
$n-2$, and the minimum risk is $1/(n-1)$ at every rate. The unbiased multiplier is $n-1$,
not the risk minimizer, and the excess risk at any multiplier is a positive quadratic in
its displacement from $n-2$. The statement uses $n=k+3$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.18, p. 333 (gamma scale family).
Proved here: the best relative-error multiplier, its risk and the unbiasedness criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem arrival_rate_relative_risk (k : ℕ) (r : ℝ) (hr : 0 < r) :
    let n := k+3
    let f := fun x : ℝ => r^n/(k+2).factorial*x^(k+2)*exp (-(r*x))
    let M := fun c : ℝ => ∫ x : ℝ in Ioi 0, f x*(c/x)
    let L := fun c : ℝ => ∫ x : ℝ in Ioi 0, f x*(c/(r*x)-1)^2
    (∀ c, M c=r ↔ c=(k+2:ℕ)) ∧
      (∀ c, L c=1/(k+2:ℕ)+(c-(k+1:ℕ))^2/((k+2:ℕ)*(k+1:ℕ))) ∧
      IsLeast (Set.range L) (1/(k+2:ℕ)) ∧ ∀ c, L c=1/(k+2:ℕ) ↔ c=(k+1:ℕ) := by
  intro n f M L
  let g := fun (j : ℕ) (x : ℝ) => x^j*exp (-(r*x))
  let C := r^n/((k+2).factorial : ℝ)
  have I j : (∫ x in Ioi (0:ℝ),g j x) = (j.factorial : ℝ)/r^(j+1) := arrival_integral j r hr
  have intg j : IntegrableOn (g j) (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [I]; positivity)
  have mult (c : ℝ) : M c = r*c/(k+2:ℕ) := by
    have e x (hx : x ∈ Ioi (0:ℝ)) : f x*(c/x) = (C*c)*g (k+1) x := by
      dsimp only [f,C,g]; rw [pow_succ x (k+1)]; field_simp [ne_of_gt hx]
    dsimp only [M]; rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul,I]
    dsimp only [C,n]; rw [Nat.factorial_succ (k+1),pow_succ r (k+2)]; push_cast
    field_simp; ring
  have risk (c : ℝ) : L c=1/(k+2:ℕ)+(c-(k+1:ℕ))^2/((k+2:ℕ)*(k+1:ℕ)) := by
    have e x (hx : x ∈ Ioi (0:ℝ)) : f x*(c/(r*x)-1)^2 =
        (C*c^2/r^2)*g k x - (C*2*c/r)*g (k+1) x + C*g (k+2) x := by
      dsimp only [f,C,g]; simp only [pow_succ x]; field_simp [ne_of_gt hx]; ring
    dsimp only [L]; rw [setIntegral_congr_fun measurableSet_Ioi e,
      integral_add (f:=fun x => (C*c^2/r^2)*g k x-(C*2*c/r)*g (k+1) x)
        (g:=fun x => C*g (k+2) x) (((intg k).const_mul _).sub ((intg (k+1)).const_mul _))
        ((intg (k+2)).const_mul _),
      integral_sub ((intg k).const_mul _) ((intg (k+1)).const_mul _)]
    simp only [integral_const_mul,I,C,n]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ r]
    field_simp; ring
  have attain : L (k+1:ℕ) = 1/(k+2:ℕ) := by rw [risk]; simp
  refine ⟨?_,risk,⟨⟨_,attain⟩,?_⟩,?_⟩
  · intro c; rw [mult,div_eq_iff (by positivity)]; exact mul_right_inj' hr.ne'
  · rintro _ ⟨c,rfl⟩; rw [risk]; exact le_add_of_nonneg_right (by positivity)
  · intro c
    rw [risk,add_eq_left,div_eq_zero_iff,or_iff_left (by positivity),sq_eq_zero_iff,sub_eq_zero]

end InformationTheory
