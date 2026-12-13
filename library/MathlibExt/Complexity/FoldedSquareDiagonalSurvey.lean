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

/-- **At balanced diagonal totals, triple shapes add nothing to pair data on a square.**
Draw iid corners from a positive probability law on a square, with rotations and reflections
unrecorded. Call the heavier diagonal's total mass $u$, so $1/2\le u<1$; the absolute
within-diagonal mass differences are $0\le x<u$ and $0\le y<1-u$. At equality of diagonal
totals either diagonal can be named first. Record pair coincidences and adjacencies and the
three-draw shapes: all equal, a specified repeated pair with its third corner adjacent or
opposite, or all distinct. The pair readings fix $u$ and $x^2+y^2$. Off balance, the triple
shapes fix both differences and hence the law up to the square symmetries. At balance they
provide no further information at all. In every case adding just the four-way coincidence
fixes the law up to symmetry, allowing exchange of the two differences only at balance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent coordinate draws. The
square-shape observation and balance criterion are derived here. -/
theorem folded_square_diagonal_survey (u x y U X Y : ℝ)
    (hu : u ∈ Ico (1 / 2 : ℝ) 1) (hU : U ∈ Ico (1 / 2 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) u) (hy : y ∈ Ico (0 : ℝ) (1 - u))
    (hX : X ∈ Ico (0 : ℝ) U) (hY : Y ∈ Ico (0 : ℝ) (1 - U)) :
    let pair := fun u x y : ℝ => (2*u*(1-u),(u^2+x^2+(1-u)^2+y^2)/2)
    let powSum := fun (u x : ℝ) (k : ℕ) => ((u+x)/2)^k+((u-x)/2)^k
    let shapes := fun u x y : ℝ => (powSum u x 3+powSum (1-u) y 3,
      powSum u x 2*(1-u)+powSum (1-u) y 2*u,
      ((u+x)/2)*((u-x)/2)*u+((1-u+y)/2)*((1-u-y)/2)*(1-u))
    let four := fun u x y => powSum u x 4+powSum (1-u) y 4
    let p := pair u x y=pair U X Y; let t := shapes u x y=shapes U X Y
    let f := four u x y=four U X Y
    (p ↔ u=U ∧ x^2+y^2=X^2+Y^2) ∧
      (p ∧ t ↔ u=U ∧ x^2+y^2=X^2+Y^2 ∧ (u=1/2 ∨ (x=X ∧ y=Y))) ∧
      ((p ∧ t ∧ f) ↔ u=U ∧ ((x=X ∧ y=Y) ∨ (u=1/2 ∧ x=Y ∧ y=X))) := by
  intro pair powSum shapes four p t f
  have sqeq {a b : ℝ} (pa : 0≤a) (pb : 0≤b) (q : a^2=b^2) : a=b := by nlinarith
  have pe : p ↔ u=U ∧ x^2+y^2=X^2+Y^2 := by
    dsimp only [p,pair]; rw [Prod.mk.injEq]; constructor
    · rintro ⟨a,b⟩; have z : (u-U)*(u+U-1)=0 := by linear_combination -a/2
      have eq : u=U := by rcases mul_eq_zero.mp z with e|e <;> linarith only [e,hu.1,hU.1]
      rw [eq] at b; exact ⟨eq,by linarith only [b]⟩
    · rintro ⟨e,q⟩; rw [e]; exact ⟨rfl,by linear_combination q/2⟩
  have tr : p ∧ t ↔ u=U ∧ x^2+y^2=X^2+Y^2 ∧ (u=1/2 ∨ (x=X ∧ y=Y)) := by
    rw [pe]; constructor
    · rintro ⟨⟨e,q⟩,h⟩; refine ⟨e,q,?_⟩; by_cases bal : u=1/2
      · exact Or.inl bal
      right; have c := congrArg Prod.fst h; change powSum u x 3+powSum (1-u) y 3=
        powSum U X 3+powSum (1-U) Y 3 at c; rw [←e] at c; dsimp only [powSum] at c
      have z : (2*u-1)*(x^2-X^2)=0 := by linear_combination (4/3)*c-(1-u)*q
      have sx := (mul_eq_zero.mp z).resolve_left (by intro eq; exact bal (by linarith only [eq]))
      exact ⟨sqeq hx.1 hX.1 (sub_eq_zero.mp sx),sqeq hy.1 hY.1 (by linarith only [sx,q])⟩
    · rintro ⟨e,q,h⟩; refine ⟨⟨e,q⟩,?_⟩; dsimp only [t,shapes,powSum]; rw [←e]
      rcases h with bal|⟨l,r⟩
      · rw [bal]; simp only [Prod.mk.injEq]
        exact ⟨by linear_combination 3*q/8,by linear_combination q/4,by linear_combination -q/8⟩
      · rw [l,r]
  refine ⟨pe,tr,?_⟩; rw [←and_assoc,tr]; constructor
  · rintro ⟨⟨e,q,h⟩,v⟩; refine ⟨e,?_⟩; rcases h with bal|z
    · dsimp only [f,four,powSum] at v; rw [←e,bal] at v
      have root : (x^2-X^2)*(x^2-Y^2)=0 := by
        linear_combination 4*v-(3/4+(x^2-X^2-Y^2+y^2)/2+X^2+Y^2-x^2)*q
      rcases mul_eq_zero.mp root with z|z
      · exact Or.inl ⟨sqeq hx.1 hX.1 (sub_eq_zero.mp z),sqeq hy.1 hY.1 (by linarith only [q,z])⟩
      · exact Or.inr ⟨bal,sqeq hx.1 hY.1 (sub_eq_zero.mp z),sqeq hy.1 hX.1 (by linarith only [q,z])⟩
    · exact Or.inl z
  · rintro ⟨e,h⟩; rcases h with ⟨l,r⟩|⟨b,l,r⟩
    · refine ⟨⟨e,by rw [l,r],Or.inr ⟨l,r⟩⟩,?_⟩; dsimp only [f]; rw [e,l,r]
    · refine ⟨⟨e,by rw [l,r,add_comm],Or.inl b⟩,?_⟩
      dsimp only [f,four,powSum]; rw [←e,b,l,r]; ring

end MathlibExt.Probability
