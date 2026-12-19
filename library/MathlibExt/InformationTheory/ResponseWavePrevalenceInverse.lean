/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Two waves of first replies identify a hidden response bias without the invitation count.**
Record a binary answer and whether it first arrived on the initial call or the callback.
Within each answer class assume a constant chance of missing a call independently of the
preceding miss. Normalize the four cell counts by replies, not by invitations. The second
to first wave ratio in each class is its miss probability. Dividing its first-wave share
by one minus that ratio and normalizing identifies the population proportions. This also
identifies the fraction of invitations that yielded no answer after two calls. For a
nonnegative normalized observation table with a strictly positive first-wave share in each
class, a fit exists exactly when the callback share in each class is smaller than its
first-wave share.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (Bernoulli probability estimation).
Proved here: the respondent-only two-wave inverse and implied total nonresponse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem response_wave_prevalence_inverse (a b c d : ℝ) (ap : 0 < a) (cp : 0 < c)
    (bn : 0 ≤ b) (dn : 0 ≤ d) (norm : a + b + c + d = 1) :
    let X := b/a; let Y := d/c
    let A := a/(1-X); let C := c/(1-Y); let Z := 1/(A+C); let P := C*Z
    let fit := fun (p x y z : ℝ) => p∈Ioo 0 1 ∧ x∈Ico 0 1 ∧ y∈Ico 0 1 ∧ 0<z ∧
      a*z=(1-p)*(1-x) ∧ b*z=(1-p)*x*(1-x) ∧ c*z=p*(1-y) ∧ d*z=p*y*(1-y)
    ((∃ p x y z,fit p x y z) ↔ b<a ∧ d<c) ∧
      (∀ p x y z,fit p x y z → x=X ∧ y=Y ∧ p=P ∧ z=Z ∧
        1-z=(1-p)*x^2+p*y^2) ∧
      (b<a → d<c → fit P X Y Z ∧ (P>c+d ↔ X<Y)) := by
  intro X Y A C Z P fit
  have inv p x y z (f : fit p x y z) : x=X ∧ y=Y ∧ p=P ∧ z=Z ∧ 1-z=(1-p)*x^2+p*y^2 := by
    obtain ⟨hp,hx,hy,zp,e1,e2,e3,e4⟩ := f
    have ex : x=X := by
      apply (eq_div_iff ap.ne').mpr; apply mul_right_cancel₀ zp.ne'; linear_combination x*e1-e2
    have ey : y=Y := by
      apply (eq_div_iff cp.ne').mpr; apply mul_right_cancel₀ zp.ne'; linear_combination y*e3-e4
    have az : A*z=1-p := by
      dsimp only [A]; rw [←ex]; field_simp [(sub_pos.mpr hx.2).ne']; linear_combination e1
    have cz : C*z=p := by
      dsimp only [C]; rw [←ey]; field_simp [(sub_pos.mpr hy.2).ne']; linear_combination e3
    have unit : (A+C)*z=1 := by linarith only [az,cz]
    have zz : z=Z := (eq_div_iff (left_ne_zero_of_mul_eq_one unit)).mpr (by linarith only [unit])
    refine ⟨ex,ey,by dsimp only [P]; rw [←zz,cz],zz,?_⟩
    linear_combination z*norm-e1-e2-e3-e4
  have make (ba : b<a) (dc : d<c) : fit P X Y Z := by
    have xx : X∈Ico (0:ℝ) 1 := ⟨div_nonneg bn ap.le,(div_lt_one ap).mpr ba⟩
    have yy : Y∈Ico (0:ℝ) 1 := ⟨div_nonneg dn cp.le,(div_lt_one cp).mpr dc⟩
    have aa : 0<A := div_pos ap (sub_pos.mpr xx.2); have cc : 0<C := div_pos cp (sub_pos.mpr yy.2)
    have zp : 0<Z := one_div_pos.mpr (add_pos aa cc)
    have unit : (A+C)*Z=1 := by dsimp only [Z]; field_simp
    have left : 1-P=A*Z := by dsimp only [P]; linarith only [unit]
    have defa : A*(1-X)=a := div_mul_cancel₀ _ (sub_pos.mpr xx.2).ne'
    have defc : C*(1-Y)=c := div_mul_cancel₀ _ (sub_pos.mpr yy.2).ne'
    have xb : X*a=b := div_mul_cancel₀ _ ap.ne'; have yd : Y*c=d := div_mul_cancel₀ _ cp.ne'
    refine ⟨⟨mul_pos cc zp,by linarith only [left,mul_pos aa zp]⟩,xx,yy,zp,?_,?_,?_,?_⟩
    · rw [left,←defa]; ring
    · rw [left,←xb,←defa]; ring
    · dsimp only [P]; rw [←defc]; ring
    · dsimp only [P]; rw [←yd,←defc]; ring
  refine ⟨⟨?_,fun ⟨l,r⟩ => ⟨P,X,Y,Z,make l r⟩⟩,inv,?_⟩
  · rintro ⟨p,x,y,z,f⟩; obtain ⟨ex,ey,_,_,_⟩ := inv _ _ _ _ f
    exact ⟨(div_lt_one ap).mp (show X<1 by rw [←ex]; exact f.2.1.2),
      (div_lt_one cp).mp (show Y<1 by rw [←ey]; exact f.2.2.1.2)⟩
  · intro ba dc; have f := make ba dc; have miss := (inv _ _ _ _ f).2.2.2.2
    refine ⟨f,?_⟩; obtain ⟨pp,xx,yy,zp,_,_,e3,e4⟩ := f
    have diff : (P-(c+d))*Z=P*(1-P)*(Y^2-X^2) := by linear_combination -P*miss-e3-e4
    have ppos := mul_pos pp.1 (sub_pos.mpr pp.2)
    calc P>c+d ↔ 0<(P-(c+d))*Z := by rw [mul_pos_iff_of_pos_right zp,sub_pos]
         _ ↔ X<Y := by rw [diff,mul_pos_iff_of_pos_left ppos,sub_pos,sq_lt_sq₀ xx.1 yy.1]

end InformationTheory
