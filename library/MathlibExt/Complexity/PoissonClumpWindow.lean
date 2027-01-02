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

/-- **Four positive count bins distinguish single and double Poisson bursts.**
Independent Poisson streams add one and two units per arrival, respectively. Their
expected arrival counts in the observation window are $x,y>0$ (equivalently, rates
$x,y$ over one time unit).
Write $a,b,c$ for count bins two, three and four relative to bin one. A positive pair
fits exactly when the inferred pair below is positive and satisfies the third-bin
relation. Using only the first two ratios can leave different positive expected counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces independent product sampling. The
positive-bin inverse for independent single and double Poisson arrivals is proved here. -/
theorem poisson_clump_window (a b c : ℝ) :
    let obs := fun x y : ℝ => ((x^2/2+y)/x,(x^3/6+x*y)/x,(x^4/24+x^2*y/2+y^2/2)/x)
    let X := (3*a*b-4*c)/(a^2-b); let Y := a*X-X^2/2
    let good := 0<X ∧ 0<Y ∧ b=a*X-X^2/3 ∧ b<a^2
    ((∃ x y : ℝ,0<x ∧ 0<y ∧ obs x y=(a,b,c)) ↔ good) ∧
      (∀ x y : ℝ,0<x → 0<y → (obs x y=(a,b,c) ↔ good ∧ x=X ∧ y=Y)) ∧
      (obs (5/4) (15/32)).1=(obs (7/4) (7/32)).1 ∧
        (obs (5/4) (15/32)).2.1=(obs (7/4) (7/32)).2.1 ∧ obs (5/4) (15/32)≠obs (7/4) (7/32) := by
  intro obs X Y good
  have solve x y (px : 0<x) (py : 0<y) (eq : obs x y=(a,b,c)) : good ∧ x=X ∧ y=Y := by
    dsimp only [obs] at eq
    obtain ⟨l,m,h⟩ := (show _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using eq)
    have A := (div_eq_iff px.ne').mp l; have B := (div_eq_iff px.ne').mp m
    have C := (div_eq_iff px.ne').mp h
    have y0 : y=a*x-x^2/2 := by linarith only [A]
    have b0 : b=a*x-x^2/3 := by
      rw [y0] at B; apply mul_left_cancel₀ px.ne'; linear_combination -B
    have pos : b<a^2 := by nlinarith only [b0,sq_nonneg (a-x/2),sq_pos_of_pos px]
    have x0 : x=X := by
      apply (eq_div_iff (sub_ne_zero.mpr pos.ne')).mpr; apply mul_left_cancel₀ px.ne'
      rw [y0] at C; linear_combination -4*C-(3*a*x+x^2)*b0
    have yy : y=Y := by dsimp only [Y]; rw [←x0]; exact y0
    exact ⟨⟨x0 ▸ px,yy ▸ py,x0 ▸ b0,pos⟩,x0,yy⟩
  have back (h : good) : obs X Y=(a,b,c) := by
    obtain ⟨px,py,rel,lower⟩ := h
    have x0 := (eq_div_iff (sub_ne_zero.mpr lower.ne')).mp (show X=(3*a*b-4*c)/(a^2-b) from rfl)
    dsimp only [obs,Y]; simp only [Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> apply (div_eq_iff px.ne').mpr
    · ring
    · linear_combination -X*rel
    · linear_combination -((3*a*X+X^2)*rel+X*x0)/4
  refine ⟨⟨fun ⟨x,y,px,py,h⟩ => (solve _ _ px py h).1,fun h => ⟨X,Y,h.1,h.2.1,back h⟩⟩,?_,?_⟩
  · intro x y px py; exact ⟨solve _ _ px py,fun ⟨h,l,r⟩ => l ▸ r ▸ back h⟩
  · norm_num [obs]

end MathlibExt.Probability
