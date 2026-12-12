/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Untied pair sums on four consecutive sites leave precisely one involution.**
Write the four positive masses in ratios $x:1:u:vx$ (every positive law has such a
representation). Discard tied draws and normalize the sum histogram over the remaining
pairs. Its five entries are proportional to $x,xu,vx^2+u,vx,uvx$. The histogram fixes
$u,v$ and leaves exactly $x$ and $u/(vx)$ as admissible ratios. These two descriptions
coincide just when $vx^2=u$. No unnormalized acceptance probability is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.24, p. 30, defines convolution on the binary cube. The
alias classification for ordinary integer sums of unequal iid labels is proved here. -/
theorem four_site_pair_sum_aliases (x u v : ℝ) (px : 0 < x) (pu : 0 < u) (pv : 0 < v) :
    let raw := fun x u v : ℝ => (![x,x*u,x*(v*x)+u,v*x,u*(v*x)] : Fin 5 → ℝ)
    let H := fun x u v i => raw x u v i/(∑ j,raw x u v j)
    let twin := u/(v*x)
    (∀ y U V,0<y → 0<U → 0<V → (H y U V=H x u v ↔ U=u ∧ V=v ∧ (y=x ∨ y=twin))) ∧
      0<twin ∧ u/(v*twin)=x ∧ (twin=x ↔ u=v*x^2) := by
  intro raw H twin
  have den a b c (pa : 0<a) (pb : 0<b) (pc : 0<c) : 0<∑ j,raw a b c j := by
    change 0<∑ j,(![a,a*b,a*(c*a)+b,c*a,b*(c*a)] : Fin 5 → ℝ) j
    norm_num [Fin.sum_univ_succ]; positivity
  have base := den _ _ _ px pu pv
  have tw : 0<twin := div_pos pu (mul_pos pv px)
  refine ⟨fun y U V py pU pV => ⟨?_,?_⟩,tw,?_,?_⟩
  · intro h; let s := ∑ j,raw x u v j; let t := ∑ j,raw y U V j
    have cross i : raw y U V i*s=raw x u v i*t :=
      (div_eq_div_iff (den _ _ _ py pU pV).ne' base.ne').mp (congrFun h i)
    have a := cross 0; have b := cross 1; have c := cross 2; have d := cross 3
    change (y*(V*y)+U)*s=(x*(v*x)+u)*t at c
    change y*s=x*t at a; change y*U*s=x*u*t at b; change V*y*s=v*x*t at d
    change (y*(V*y)+U)*s=(x*(v*x)+u)*t at c
    have pos : 0<y*s := mul_pos py base
    have Uu : U=u := by apply mul_left_cancel₀ pos.ne'; linear_combination b-u*a
    have Vv : V=v := by apply mul_left_cancel₀ pos.ne'; linear_combination d-v*a
    rw [Uu,Vv] at c
    have fact : (y-x)*(v*x*y-u)=0 := by
      apply mul_right_cancel₀ base.ne'; linear_combination x*c-(x*(v*x)+u)*a
    refine ⟨Uu,Vv,?_⟩; rcases mul_eq_zero.mp fact with l|r
    · exact Or.inl (sub_eq_zero.mp l)
    · right; apply (eq_div_iff (mul_pos pv px).ne').mpr; linarith only [r]
  · rintro ⟨hu,hv,choice⟩; subst U; subst V; rcases choice with h|h; · rw [h]
    rw [h]
    funext i; apply (div_eq_div_iff (den _ _ _ tw pu pv).ne' base.ne').mpr
    have prop j : raw twin u v j*x=raw x u v j*twin := by
      fin_cases j <;> dsimp [raw,twin] <;> field_simp [pv.ne',px.ne']; ring
    have total := sum_congr (s₁ := univ) rfl (fun j _ => prop j); simp only [←sum_mul] at total
    apply mul_right_cancel₀ px.ne'; linear_combination (∑ j,raw x u v j)*prop i-raw x u v i*total
  · dsimp only [twin]; field_simp
  · rw [div_eq_iff (mul_pos pv px).ne']; constructor <;> intro e <;> linarith only [e]

end MathlibExt.Probability
