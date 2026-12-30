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
open Real Set MeasureTheory

private theorem expQuad (a b c : ℝ) : (∫ x : ℝ in Ioi 0,exp (-x)*((a*x+b)^2+c))=
    (a+b)^2+a^2+c := by
  let f := fun (j : ℕ) (x : ℝ) => exp (-x)*x^j
  have mem (j : ℕ) : IntegrableOn (f j) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show 0<(j:ℝ)+1 by positivity)
    simpa [f] using h
  have moment (j : ℕ) : (∫ x in Ioi 0,f j x)=(j.factorial:ℝ) := by
    have h := Real.Gamma_eq_integral (show 0<(j:ℝ)+1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h; simpa [f] using h.symm
  have pt x : exp (-x)*((a*x+b)^2+c)=a^2*f 2 x+(2*a*b)*f 1 x+(b^2+c)*f 0 x := by dsimp [f]; ring
  have t1 : IntegrableOn (fun x => a^2*f 2 x+2*a*b*f 1 x) (Ioi 0) :=
    ((mem 2).const_mul _).add ((mem 1).const_mul _)
  simp_rw [pt]; rw [integral_add t1 ((mem 0).const_mul _),
    integral_add ((mem 2).const_mul _) ((mem 1).const_mul _)]
  simp_rw [integral_const_mul,moment]; norm_num; ring

/-- **The best blend of the mean and median of three Laplace readings.**
Use the independent unit-exponential spacing representation of three iid unit-scale Laplace
errors. When all signs agree the ordered magnitudes have gaps $X/3,Y/2,Z$; for a two-to-one
sign split the majority magnitudes have gaps $X/2,Y$ and the opposite magnitude is $Z$.
These cases have probabilities $1/4$ and $3/4$. In the estimator that puts weight $w$ on
the median and $1-w$ on the mean, squared location risk is $191/324+(w-5/9)^2/4$.
Neither the mean nor the median alone attains the minimum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 479 (Laplace amplitude model).
Proved here: the joint mean–median risk and the optimal blend for three readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_triple_location_risk :
    let E := fun (f : ℝ → ℝ) => ∫ x : ℝ in Ioi 0,exp (-x)*f x
    let R := fun w : ℝ => E (fun x => E (fun y => E (fun z =>
      ((1-w)*(x/3+y/3+z/3)+w*(x/3+y/2))^2)))/4+
      3*E (fun x => E (fun y => E (fun z => ((1-w)*(x+y-z)/3+w*x/2)^2)))/4
    (∀ w,R w=191/324+(w-5/9)^2/4) ∧ R 0=2/3 ∧ R 1=23/36 ∧
      ∀ w : ℝ,(∀ t,R w≤R t) ↔ w=5/9 := by
  intro E R
  have ident a b c : E (fun x => E (fun y => E (fun z => (a*x+b*y+c*z)^2)))=
      (a+b+c)^2+a^2+b^2+c^2 := by
    have one x y : E (fun z => (a*x+b*y+c*z)^2)=(b*y+(a*x+c))^2+c^2 := by
      convert expQuad c (a*x+b*y) 0 using 1
      · congr 1; funext z; ring
      · ring
    have two x : E (fun y => (b*y+(a*x+c))^2+c^2)=(a*x+(b+c))^2+(b^2+c^2) := by
      rw [show E (fun y => (b*y+(a*x+c))^2+c^2)=_ from expQuad b (a*x+c) (c^2)]; ring
    simp_rw [one,two]; rw [show E (fun x => (a*x+(b+c))^2+(b^2+c^2))=_ from expQuad a (b+c) _]; ring
  have form w : R w=191/324+(w-5/9)^2/4 := by
    dsimp only [R]; simp_rw [show ∀ x y z : ℝ,(1-w)*(x/3+y/3+z/3)+w*(x/3+y/2)=
      (1/3)*x+((1-w)/3+w/2)*y+((1-w)/3)*z by intros; ring,
      show ∀ x y z : ℝ,(1-w)*(x+y-z)/3+w*x/2=((1-w)/3+w/2)*x+((1-w)/3)*y+
        (-(1-w)/3)*z by intros; ring,ident]; ring
  refine ⟨form,by rw [form]; norm_num,by rw [form]; norm_num,?_⟩; intro w; constructor
  · intro best; have h := best (5/9); rw [form,form] at h; nlinarith only [h,sq_nonneg (w-5/9)]
  · rintro rfl t; rw [form,form]; nlinarith only [sq_nonneg (t-5/9)]

end InformationTheory
