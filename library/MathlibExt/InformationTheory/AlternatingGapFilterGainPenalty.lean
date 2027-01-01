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

/-- **Unequal observation gaps charge fixed-gain filters differently in calendar time.**
A random walk accumulates variance $q>0$ per unit time. Measurement errors are mutually
independent, independent of the walk, and have variance $r>0$. Gaps alternate between
$h-s$ and $h+s$, with $0\le s<h$. Update at each
reading with a fixed gain $g\in(0,1)$ and write $b=(1-g)^2$. At stationarity the mean
post-update variance over arrivals is $A_g=(bqh+g^2r)/(1-b)$, independent of $s$. The calendar-time
average of the prediction-error variance is instead $A_g+qh/2+s^2 C_g$, where
$C_g=q(1-b)/[2h(1+b)]$. Given two gains $g<t$, calendar time favors the smaller one
exactly when $s^2(C_t-C_g)\ge A_g-A_t$, with a strictly positive penalty difference.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation for a noisy dynamical system.
Proved here: the periodic variance fit and the gain-comparison boundary under time weighting.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem alternating_gap_filter_gain_penalty (h s q r : ℝ) (hp : 0 < h) (qp : 0 < q)
    (rp : 0 < r) (hs : s ∈ Set.Ico (0 : ℝ) h) :
    let B := fun g : ℝ => (1-g)^2
    let A := fun g : ℝ => (B g*q*h+g^2*r)/(1-B g)
    let U := fun g : ℝ => B g*q*s/(1+B g)
    let C := fun g : ℝ => q*(1-B g)/(2*h*(1+B g))
    let fit := fun g x y : ℝ => x=B g*(y+q*(h-s))+g^2*r ∧ y=B g*(x+q*(h+s))+g^2*r
    let F := fun x y : ℝ => ((h+s)*x+(h-s)*y+q*((h+s)^2+(h-s)^2)/2)/(2*h)
    let R := fun g => F (A g-U g) (A g+U g)
    (∀ g∈Set.Ioo (0:ℝ) 1,∀ x y,fit g x y ↔ x=A g-U g ∧ y=A g+U g) ∧
      (∀ g∈Set.Ioo (0:ℝ) 1,0<A g-U g ∧ R g=A g+q*h/2+s^2*C g) ∧
      ∀ g∈Set.Ioo (0:ℝ) 1,∀ t∈Set.Ioo (0:ℝ) 1,g<t → 0<C t-C g ∧
        (R g≤R t ↔ (A g-A t)/(C t-C g)≤s^2) := by
  intro B A U C fit F R
  have pos g (hg : g∈Set.Ioo (0:ℝ) 1) : 0<B g := sq_pos_of_pos (sub_pos.mpr hg.2)
  have small g (hg : g∈Set.Ioo (0:ℝ) 1) : 0<1-B g := by
    dsimp only [B]; nlinarith only [hg.1,mul_pos hg.1 (sub_pos.mpr hg.2)]
  have eqA g (hg : g∈Set.Ioo (0:ℝ) 1) : A g*(1-B g)=B g*q*h+g^2*r :=
    div_mul_cancel₀ _ (small g hg).ne'
  have eqU g (hg : g∈Set.Ioo (0:ℝ) 1) : U g*(1+B g)=B g*q*s :=
    div_mul_cancel₀ _ (by linarith only [pos g hg])
  have cal g (hg : g∈Set.Ioo (0:ℝ) 1) : R g=A g+q*h/2+s^2*C g := by
    dsimp only [R,F,C,U]; have b := pos g hg; field_simp; ring
  refine ⟨?_,?_,?_⟩
  · intro g hg x y; have ea := eqA g hg; have eu := eqU g hg
    constructor
    · rintro ⟨f₁,f₂⟩; have plus : x+y=2*A g := by
        apply (mul_right_cancel₀ (small _ hg).ne'); linarith only [f₁,f₂,ea]
      have minus : y-x=2*U g := by
        apply (mul_right_cancel₀ (by linarith only [pos g hg] : 1+B g≠0)); linarith only [f₁,f₂,eu]
      exact ⟨by linarith only [plus,minus],by linarith only [plus,minus]⟩
    · rintro ⟨rfl,rfl⟩; constructor <;> linarith only [ea,eu]
  · intro g hg; refine ⟨?_,cal _ hg⟩
    have bg := pos _ hg; have bs := small _ hg
    have d : U g≤B g*q*s := by
      dsimp only [U]; exact div_le_self (mul_nonneg (mul_pos bg qp).le hs.1) (by linarith only [bg])
    have p : B g*q*h<A g := by
      dsimp only [A]; apply (lt_div_iff₀ bs).mpr
      nlinarith only [mul_pos (mul_pos (sq_pos_of_pos bg) qp) hp,
        mul_pos (sq_pos_of_pos hg.1) rp]
    exact sub_pos.mpr (d.trans_lt ((mul_lt_mul_of_pos_left hs.2 (mul_pos bg qp)).trans p))
  · intro g hg t ht gt
    have cmp : B t<B g := by
      dsimp only [B]
      exact (sq_lt_sq₀ (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hg.2.le)).mpr
        (by linarith only [gt])
    have p := pos _ hg; have z := pos _ ht
    have dc : C t-C g= q*(B g-B t)/(h*(1+B g)*(1+B t)) := by dsimp only [C]; field_simp; ring
    have cp : 0<C t-C g := dc ▸ div_pos (mul_pos qp (sub_pos.mpr cmp)) (by positivity)
    refine ⟨cp,?_⟩; rw [cal _ hg,cal _ ht,div_le_iff₀ cp]
    constructor <;> intro e <;> linarith only [e]

end InformationTheory
