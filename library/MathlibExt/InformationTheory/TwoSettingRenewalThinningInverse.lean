/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Two refractory settings separate missed renewal records from waiting-time noise.**
At either setting an underlying renewal interval is a fixed refractory duration $d_i\ge0$
plus a fresh exponential wait of mean $a>0$. Each completion is independently retained
with probability $0<p\le1$, after renewal rather than during the refractory interval.
Write $x<y$ for the two positive observed mean intervals and $u,v$ for their variances.
Then $(v-u)/(y^2-x^2)$ is the missing fraction and $u-(1-p)x^2$ is $a^2/p$.
The parameters are unique, including zero refractory time at the first setting. Feasibility
is equivalent to a missing fraction in $[0,1)$ and an inferred $a$ in $(0,px]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential waiting laws.
Proved here: recovery of retention, waiting-time scale and two refractory times from moments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_setting_renewal_thinning_inverse (x y u v : ℝ) (xp : 0 < x) (xy : x < y) :
    let z := (v-u)/(y^2-x^2); let P := 1-z; let H := u-z*x^2; let A := sqrt (P*H)
    let D := P*x-A; let E := P*y-A
    let M := fun p a d : ℝ => (a+d)/p
    let V := fun p a d : ℝ => a^2/p+(1-p)*(a+d)^2/p^2
    let ok := z∈Set.Ico (0:ℝ) 1 ∧ 0<H ∧ A≤P*x
    let fit := fun p a d e : ℝ => p∈Set.Ioc (0:ℝ) 1 ∧ 0<a ∧ 0≤d ∧ d<e ∧
      M p a d=x ∧ M p a e=y ∧ V p a d=u ∧ V p a e=v
    ∀ p a d e,fit p a d e ↔ ok ∧ p=P ∧ a=A ∧ d=D ∧ e=E := by
  intro z P H A D E M V ok fit
  have diff : 0<y^2-x^2 := sub_pos.mpr ((sq_lt_sq₀ xp.le (xp.trans xy).le).mpr xy)
  have eqz : z*(y^2-x^2)=v-u := div_mul_cancel₀ _ diff.ne'
  have var p a d : V p a d=a^2/p+(1-p)*(M p a d)^2 := by dsimp only [M,V]; ring
  intro p a d e; constructor
  · rintro ⟨pi,ap,dn,de,md,me,vd,ve⟩; have pp := pi.1
    rw [var,md] at vd; rw [var,me] at ve
    have missing : z=1-p := (div_eq_iff diff.ne').mpr (by linarith only [vd,ve])
    have ep : p=P := by dsimp only [P]; rw [missing]; ring
    have hh : H=a^2/p := by dsimp only [H]; rw [missing]; linarith only [vd]
    have ea : a=A := by dsimp only [A]; rw [←ep,hh,show p*(a^2/p)=a^2 by field_simp,sqrt_sq ap.le]
    have d₀ := (div_eq_iff pp.ne').mp md; have e₀ := (div_eq_iff pp.ne').mp me
    have ed : d=D := by dsimp only [D]; rw [←ep,←ea]; linarith only [d₀]
    have ee : e=E := by dsimp only [E]; rw [←ep,←ea]; linarith only [e₀]
    refine ⟨⟨⟨by rw [missing]; linarith only [pi.2],by rw [missing]; linarith only [pp]⟩,
      hh ▸ div_pos (sq_pos_of_pos ap) pp,by rw [←ep,←ea]; linarith only [d₀,dn]⟩,ep,ea,ed,ee⟩
  · rintro ⟨⟨zi,hp,ad⟩,rfl,rfl,rfl,rfl⟩; have pp : 0<P := sub_pos.mpr zi.2
    have ap : 0<A := sqrt_pos.mpr (mul_pos pp hp)
    have a₂ : A^2=P*H := sq_sqrt (mul_pos pp hp).le
    have vd : V P A D=u := by
      rw [var]; dsimp only [M,D]; rw [a₂]; field_simp; dsimp only [P,H]; ring
    have ve : V P A E=v := by
      rw [var]; dsimp only [M,E]; rw [a₂]; field_simp; dsimp only [P,H]
      nlinarith only [eqz,congrArg (fun t : ℝ => t*(1-z)^2) eqz,
        congrArg (fun t : ℝ => t*(1-z)) eqz]
    refine ⟨⟨pp,by dsimp only [P]; linarith only [zi.1]⟩,ap,sub_nonneg.mpr ad,?_,?_,?_,vd,ve⟩
    · dsimp only [D,E]; nlinarith only [mul_pos pp (sub_pos.mpr xy)]
    · dsimp only [M,D]; field_simp; ring
    · dsimp only [M,E]; field_simp; ring

end InformationTheory
