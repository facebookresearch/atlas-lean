/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Four caliper bearings separate a rectangular outline from a constant width bias.**
For real $a,b,g$ with $b<a$ and real $r,s$ with $r^2+s^2=1$, consider the four readings
$g+ar+bs$, $g+as+br$, $g+(a(r+s)+b(r-s))/\sqrt2$ and $g+(a(r-s)+b(r+s))/\sqrt2$. For a second
choice $A,B,G,R,S$ with $B<A$ and $R^2+S^2=1$, the two quadruples agree exactly when $r=R$,
$s=S$ and $a-b=A-B$, and either $a=A$, $b=B$ and $g=G$, or $s=(\sqrt2-1)r$ and
$2g+(a+b)(r+s)=2G+(A+B)(r+s)$. No sign conditions are needed.

Read geometrically, $a>b>0$ are the side lengths of a rectangle whose orientation lies strictly
between zero and $45$ degrees, with cosine $r$ and sine $s$ (so $0<s<r$), and $g$ is a common
offset; the readings are then its measured widths in the horizontal, vertical and two diagonal
directions. The theorem proves the algebraic equivalence, not this reading.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, asks about linear estimation for a specified design.
Proved here: the exact ambiguity from four projections with unknown orientation and bias.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_bearing_blurred_rectangle (a b g r s A B G R S : ℝ)
    (ab : b < a) (AB : B < A) (norm : r ^ 2 + s ^ 2 = 1) (norm' : R ^ 2 + S ^ 2 = 1) :
    let h := sqrt 2
    let f := fun (a b g r s : ℝ) => (g+a*r+b*s,g+a*s+b*r,
      g+(a*(r+s)+b*(r-s))/h,g+(a*(r-s)+b*(r+s))/h)
    f a b g r s=f A B G R S ↔ r=R ∧ s=S ∧ a-b=A-B ∧
      ((a=A ∧ b=B ∧ g=G) ∨ (s=(h-1)*r ∧ 2*g+(a+b)*(r+s)=2*G+(A+B)*(r+s))) := by
  intro h f; have hp : 0<h := sqrt_pos.mpr (by norm_num)
  have hh : h^2=2 := sq_sqrt (by norm_num)
  dsimp only [f]; simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨e₀,e₁,e₂,e₃⟩; field_simp at e₂ e₃
    have sy : (a-b)*s=(A-B)*S := by linarith only [e₂,e₃]
    have sx : (a-b)*r=(A-B)*R := by linarith only [e₀,e₁,sy]
    have sq : (a-b)^2=(A-B)^2 := calc
      _ = ((a-b)*r)^2+((a-b)*s)^2 := by linear_combination -(a-b)^2*norm
      _ = ((A-B)*R)^2+((A-B)*S)^2 := by rw [sx,sy]
      _ = _ := by linear_combination (A-B)^2*norm'
    have d := (sq_eq_sq₀ (sub_pos.mpr ab).le (sub_pos.mpr AB).le).mp sq
    rw [←d] at sx sy
    have rr := mul_left_cancel₀ (sub_pos.mpr ab).ne' sx
    have ss := mul_left_cancel₀ (sub_pos.mpr ab).ne' sy
    subst R; subst S; refine ⟨rfl,rfl,d,?_⟩
    have ax : 2*g+(a+b)*(r+s)=2*G+(A+B)*(r+s) := by linarith only [e₀,e₁]
    have dg : 2*(g-G)+h*((a+b)-(A+B))*r=0 := by
      linear_combination h/2*(e₂+e₃)-(g-G)*hh
    have cut : ((a+b)-(A+B))*(s-(h-1)*r)=0 := by linarith only [ax,dg]
    rcases mul_eq_zero.mp cut with equal|ang
    · have eq : a=A := by linarith only [equal,d]
      have eq' : b=B := by linarith only [equal,d]
      left; refine ⟨eq,eq',?_⟩; rw [eq,eq'] at e₀; linarith only [e₀]
    · exact Or.inr ⟨sub_eq_zero.mp ang,ax⟩
  · rintro ⟨rfl,rfl,delta,⟨rfl,rfl,rfl⟩|⟨angle,ax⟩⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · have dr := congrArg (fun z : ℝ => z*r) delta
      have ds := congrArg (fun z : ℝ => z*s) delta
      have ph := congrArg (fun z : ℝ => z*(a+b-A-B)) angle
      refine ⟨by linarith only [ax,dr,ds],by linarith only [ax,dr,ds],?_,?_⟩ <;> field_simp
      · linear_combination h/2*(ax-ph)-(r*(a+b-A-B)/2)*hh+ds
      · linear_combination h/2*(ax-ph)-(r*(a+b-A-B)/2)*hh-ds

end InformationTheory
