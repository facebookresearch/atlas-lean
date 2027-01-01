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
open Set

/-- **A third electorate with a first-name deficit exists exactly below a boundary.**
In a three-name electorate the last two names have equal probability, and the first has
probability $(1+2z)/3$. Each panel consists of two iid voters, and panels are independent.
Choose one rule for both panels independently of all votes. With probability strictly between
zero and one, select a voter uniformly in each panel, independently of all votes and of the
other selection. Otherwise keep equal votes and report the absent name when votes differ.
Score the first name by one and the others by minus one half. Under the absent-name rule the
first-name probability is $((1+2z)^2+2(1-z)^2)/9$, so the mean score is $z^2$. Conditional on
the rule the scores are independent. Suppose two models with $0<x<y<1$ agree on the single
mean $m$ and the expected product of the two scores. A third
model with strictly positive name probabilities and a *negative* first-name contrast fits
both readings exactly when $x+y+2xy<1$. If it fits, its contrast is uniquely
$z=-(x+y+xy)/(1+x+y)$ and its random-voter probability is $(m-z^2)/(z-z^2)$. Equality in
the boundary condition would give the first name zero mass and is not admissible. The
regression exhibits three different electorates agreeing on every named two-panel outcome.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product sampling.
The deficit-electorate boundary is derived here. -/
theorem absent_name_moderator_replicas (x y a b : ℝ) (range : 0 < x ∧ x < y ∧ y < 1)
    (pa : a ∈ Ioo (0 : ℝ) 1) (pb : b ∈ Ioo (0 : ℝ) 1) :
    let raw := fun (t c : ℝ) (j : ℕ) => c*t^j+(1-c)*(t^2)^j
    let m := raw x a 1; let e := raw x a 2
    let z := -(x+y+x*y)/(1+x+y)
    let fit := fun t c : ℝ => t ∈ Ioo (-(1:ℝ)/2) 0 ∧ c ∈ Ioo (0 : ℝ) 1 ∧
      raw t c 1=m ∧ raw t c 2=e
    raw y b 1=m → raw y b 2=e →
      ((∃ t c,fit t c) ↔ x+y+2*x*y<1) ∧
      ∀ t c,fit t c ↔ x+y+2*x*y<1 ∧ t=z ∧ c=(m-z^2)/(z-z^2) := by
  intro raw m e z fit mY eY
  have px := range.1; have xy := range.2.1; have y1 := range.2.2; have py := px.trans xy
  have x1 := xy.trans y1
  let P := fun t : ℝ => t^3-m*(t+t^2)+e
  have core t c (u : raw t c 1=m) (v : raw t c 2=e) : P t=0 := by
    dsimp only [raw] at u v; dsimp only [P]; linear_combination (t+t^2)*u-v
  have X := core x a rfl rfl; have Y := core y b mY eY
  have denom : 0<1+x+y := by linarith only [px,py]
  have mid : m*(1+x+y)=x^2+x*y+y^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy.ne); dsimp only [P] at X Y; linear_combination Y-X
  have zdef : z*(1+x+y)= -(x+y+x*y) := div_mul_cancel₀ _ denom.ne'
  have sum : x+y+z=m := by apply mul_right_cancel₀ denom.ne'; linear_combination zdef-mid
  have neg : z<0 := div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) denom
  have inside : -(1:ℝ)/2<z ↔ x+y+2*x*y<1 := by
    dsimp only [z]; rw [lt_div_iff₀ denom]; constructor <;> intro h <;> linarith only [h]
  have xm : m<x := by
    dsimp only [m,raw]; nlinarith only [mul_pos (sub_pos.mpr pa.2) (mul_pos px (sub_pos.mpr x1))]
  have ym : y^2<m := by
    rw [←mY]; dsimp only [raw]; nlinarith only [mul_pos pb.1 (mul_pos py (sub_pos.mpr y1))]
  have mpos : 0<m := (sq_nonneg y).trans_lt ym
  have ym' : x^2<y := by nlinarith only [mul_pos px (sub_pos.mpr x1),xy]
  have upper : m<z^2 := by
    have id : (z^2-m)*(1+x+y)^2=(x-y^2)*(y-x^2) := by
      linear_combination (z*(1+x+y)-(x+y+x*y))*zdef-(1+x+y)*mid
    have good := mul_pos (sub_pos.mpr (ym.trans xm)) (sub_pos.mpr ym')
    rw [←id] at good; exact sub_pos.mp ((mul_pos_iff_of_pos_right (sq_pos_of_pos denom)).mp good)
  have nz : z-z^2<0 := by linarith only [neg,sq_nonneg z]
  have fact t : P t=(t-x)*(t-y)*(t-z) := by
    dsimp only [P] at X ⊢; linear_combination X+(t-x)*((t-y)*sum-mid)
  have rule t c : fit t c ↔ x+y+2*x*y<1 ∧ t=z ∧ c=(m-z^2)/(z-z^2) := by
    constructor
    · rintro ⟨tt,_,u,v⟩; have root := core _ _ u v; rw [fact] at root
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr (tt.2.trans px).ne) (sub_ne_zero.mpr (tt.2.trans py).ne)))
      subst t; refine ⟨inside.mp tt.1,rfl,(eq_div_iff nz.ne).mpr ?_⟩
      dsimp only [raw] at u; linear_combination u
    · rintro ⟨bound,rfl,rate⟩; have ce := (eq_div_iff nz.ne).mp rate
      have root : P z=0 := by rw [fact,sub_self,mul_zero]
      dsimp only [P] at root
      refine ⟨⟨inside.mpr bound,neg⟩,?_,?_,?_⟩
      · rw [rate]; exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr upper) nz,
          (div_lt_iff_of_neg nz).mpr (by linarith only [neg,mpos])⟩
      · dsimp only [raw]; linear_combination ce
      · dsimp only [raw]; linear_combination (z+z^2)*ce-root
  exact ⟨⟨fun ⟨t,c,h⟩ => ((rule t c).mp h).1,fun bound => ⟨_,_,(rule ..).mpr ⟨bound,rfl,rfl⟩⟩⟩,rule⟩

end MathlibExt.Probability
