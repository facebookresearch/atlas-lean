/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two named dropout surveys of a maximum have at most one alternative calibration.**
At each observed cut, two independent ordered frontiers have interior CDF values. Measure
the baseline maximum CDF $p$ and the same CDF after independently omitting the first or the
second frontier with its own fixed probability in $(0,1]$. Let $x,y>0$ be the two increases
divided by $p$. With reciprocal omission probabilities $u,v\ge1$, the marginal CDFs are
$1/(1+ux)$ and $1/(1+vy)$. Suppose both normalized increases decrease strictly between
two specified cuts. The baseline across all observed cuts has at most one other calibration.
The two anchor points $(1/x,1/y)$ give slope $k>0$ and intercept $h$. The only possible
alternative is $((v+h)/k,ku-h)$, and it fits precisely when it is admissible and all points
lie on that line, unless it equals the original. The algebraic test needs no ordering of
the other cuts; its two inverse omission probabilities must each be at least one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product sampling.
The two-dropout maximum calibration is derived here. -/
theorem frontier_dropout_calibration_twin {I : Type*} (x y : I → ℝ) (i j : I)
    (pos : ∀ l, 0 < x l ∧ 0 < y l) (dx : x j < x i) (dy : y j < y i)
    (u v : ℝ) (ok : 1 ≤ u ∧ 1 ≤ v) :
    let X := fun l => 1/x l; let Y := fun l => 1/y l
    let k := (Y j-Y i)/(X j-X i); let h := Y i-k*X i
    let F := fun (U V : ℝ) l => 1/((1+U*x l)*(1+V*y l))
    let fits := fun U V => 1≤U ∧ 1≤V ∧ ∀ l,F U V l=F u v l
    0<k ∧ ∀ U V : ℝ, fits U V ↔ (U=u ∧ V=v) ∨
      (U=(v+h)/k ∧ V=k*u-h ∧ 1≤U ∧ 1≤V ∧ ∀ l,Y l=k*X l+h) := by
  intro X Y k h F fits
  have px := one_div_lt_one_div_of_lt (pos j).1 dx
  have py := one_div_lt_one_div_of_lt (pos j).2 dy
  have den : 0<X j-X i := sub_pos.mpr px
  have pk : 0<k := div_pos (sub_pos.mpr py) den
  have slope : k*(X j-X i)=Y j-Y i := div_mul_cancel₀ _ den.ne'
  have algebra (U V : ℝ) l : F U V l=F u v l ↔
      (U-u)*Y l+(V-v)*X l+(U*V-u*v)=0 := by
    dsimp only [F,X,Y]; rw [one_div,one_div,inv_inj]
    have nz := mul_ne_zero (pos l).1.ne' (pos l).2.ne'
    constructor
    · intro e; apply mul_right_cancel₀ nz; field_simp [(pos l).1.ne',(pos l).2.ne']
      linear_combination e
    · intro e; field_simp [(pos l).1.ne',(pos l).2.ne'] at e; linear_combination e
  refine ⟨pk,?_⟩; intro U V; constructor
  · rintro ⟨pU,pV,obs⟩; have eq l := (algebra U V l).mp (obs l)
    have rel : V-v= -k*(U-u) := by
      apply mul_right_cancel₀ den.ne'; linear_combination eq j-eq i+(U-u)*slope
    by_cases same : U=u
    · exact Or.inl ⟨same,by rw [same,sub_self,mul_zero] at rel; linarith only [rel]⟩
    right; have nz := sub_ne_zero.mpr same
    have prod l : (U-u)*(Y l-k*X l+v-k*U)=0 := by linear_combination eq l-(X l+U)*rel
    have id l := (mul_eq_zero.mp (prod l)).resolve_left nz
    have root : U=(v+h)/k := (eq_div_iff pk.ne').mpr (by dsimp only [h]; linarith only [id i])
    have vv : V=k*u-h := by dsimp only [h]; linear_combination rel+id i
    exact ⟨root,vv,pU,pV,fun l => by dsimp only [h]; linarith only [id l,id i]⟩
  · rintro (⟨rfl,rfl⟩|⟨rt,vt,pU,pV,line⟩)
    · exact ⟨ok.1,ok.2,fun _ => rfl⟩
    · refine ⟨pU,pV,fun l => (algebra U V l).mpr ?_⟩
      have rd := (eq_div_iff pk.ne').mp rt; rw [line,vt]; linear_combination (u+X l)*rd

end MathlibExt.Probability
