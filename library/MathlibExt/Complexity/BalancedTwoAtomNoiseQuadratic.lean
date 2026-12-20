/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real

/-- **A unique two-atom noise coefficient cancels the odd part of the normalized quadratic.**
Let $0<\alpha<\beta$ and let the positive masses be $\alpha u,\beta v$, of sum one.
At the respective scores $(1+y)/\alpha,(1-y)/\beta$ consider the squared mean plus
$r$ times the variance. There is a unique real $r$ making this quadratic even. Its
constant and quadratic coefficients are $2(u+v)/(\alpha+\beta)$ and
$2(v-u)/(\beta-\alpha)$. For masses $\alpha^p,\beta^p$ the quadratic coefficient is
twice the secant slope of $x^{p-1}$, and for $y\in[-1,1]$ the weighted $p$-moment
$\alpha u|(1+y)/\alpha|^p+\beta v|(1-y)/\beta|^p$ equals $(1+y)^p+(1-y)^p$, so it is even in $y$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.20(c–f), pp. 318–319, which asks for cancellation and the
quadratic coefficient for 1<p<2 and 0<λ<1/2 at the proposed squared noise rate. For general
positive two-atom coordinates the unique real cancellation coefficient and the constant and
quadratic coefficients are proved here; the theorem does not assert that this coefficient lies
in $[0,1]$. -/
theorem balanced_two_atom_noise_quadratic (α β u v : ℝ) (ha : 0 < α) (hb : α < β)
    (hu : 0 < u) (hv : 0 < v) (mass : α * u + β * v = 1) :
    let Q := fun r y : ℝ => (u*(1+y)+v*(1-y))^2+
      r*(α*u)*(β*v)*((1+y)/α-(1-y)/β)^2
    let R := (v^2-u^2)*α*β/(u*v*(β^2-α^2))
    (∀ r : ℝ,(∀ y : ℝ,Q r y=Q r (-y)) ↔ r=R) ∧
      (∀ y,Q R y=2*(u+v)/(α+β)+2*(v-u)/(β-α)*y^2) ∧
      ∀ p : ℝ, α*u=α^p → β*v=β^p →
        2*(v-u)/(β-α)=2*(β^(p-1)-α^(p-1))/(β-α) ∧
        ∀ y∈Set.Icc (-1:ℝ) 1,
          α*u*|(1+y)/α|^p+β*v*|(1-y)/β|^p=(1+y)^p+(1-y)^p := by
  intro Q R
  have bp := ha.trans hb
  have diff : 0<β^2-α^2 := sub_pos.mpr ((sq_lt_sq₀ ha.le bp.le).mpr hb)
  have d : 0<u*v*(β^2-α^2) := by positivity
  have form y : Q R y=2*(u+v)/(α+β)+2*(v-u)/(β-α)*y^2 := by
    conv_rhs => rw [← mul_one (_+_),← mass]
    dsimp [Q,R]; field_simp [ha.ne',bp.ne',hu.ne',hv.ne',diff.ne',
      (add_pos ha bp).ne',(sub_pos.mpr hb).ne']
    ring
  refine ⟨?_,form,?_⟩
  · intro r; constructor
    · intro h; have e := h 1
      dsimp [Q] at e; dsimp [R]; apply (eq_div_iff d.ne').mpr
      norm_num at e; field_simp [ha.ne',bp.ne'] at e; nlinarith only [e]
    · rintro rfl y; rw [form,form]; ring
  · intro p ap bpow
    have A : u=α^(p-1) := by rw [rpow_sub ha, rpow_one,← ap,mul_div_cancel_left₀ _ ha.ne']
    have B : v=β^(p-1) := by rw [rpow_sub bp, rpow_one,← bpow,mul_div_cancel_left₀ _ bp.ne']
    refine ⟨by rw [A,B],?_⟩; intro y hy
    have l : 0≤1+y := by linarith [hy.1]
    have r : 0≤1-y := by linarith [hy.2]
    rw [abs_of_nonneg (div_nonneg l ha.le),abs_of_nonneg (div_nonneg r bp.le),
      div_rpow l ha.le,div_rpow r bp.le,ap,bpow,mul_div_cancel₀ _ (rpow_pos_of_pos ha p).ne',
      mul_div_cancel₀ _ (rpow_pos_of_pos bp p).ne']

end MathlibExt.Complexity
