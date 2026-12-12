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

/-- **One coupling strength can hide opposite loop signs on a triangle and adjoining square.**
A triangle and a square share a root spin. Conditional on the root, all other spins
are independent fair signs.
Multiply factors $1+t w_{ij}x_ix_j$ over the edges. Write $A,B>0$ for the respective
products of edge magnitudes. The mean observes both signs of the cycle products at any
positive $t$ with $A t^3,B t^4<1$, except at $t=A/B$. There the mixed-sign pairs alias,
while the equal-sign pairs remain distinguishable. Signs can be put on one edge of each
loop: the formula below also evaluates the conditional average for arbitrary edge weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.35(a), p. 379, asks for the Boolean optimum of a signed
four-cycle. The identifiability of two loop parities from a finite-temperature spin average is
proved here. -/
theorem shared_spin_loop_signs (a b c d e f g : ℝ) (t : ℝ) (pt : 0 < t) :
    let E := fun (F : ℝ → ℝ) => (F 1+F (-1))/2
    let tri := fun z (a b c : ℝ) => E fun x => E fun y =>
      (1+t*a*z*x)*(1+t*b*x*y)*(1+t*c*y*z)
    let sq := fun z (d e f g : ℝ) => E fun x => E fun y => E fun u =>
      (1+t*d*z*x)*(1+t*e*x*y)*(1+t*f*y*u)*(1+t*g*u*z)
    let A := a*b*c; let B := d*e*f*g
    let Z := fun s r : ℝ => E fun z => tri z (s*a) b c*sq z (r*d) e f g
    (∀ s r,Z s r=(1+s*A*t^3)*(1+r*B*t^4)) ∧
      (0<A → 0<B → A*t^3<1 → B*t^4<1 → ∀ s r S R : ℝ,s^2=1 → r^2=1 → S^2=1 → R^2=1 →
        (Z s r=Z S R ↔ (s=S ∧ r=R) ∨ t=A/B ∧ s=R ∧ r=S)) := by
  intro E tri sq A B Z
  have three z (a b c : ℝ) (hz : z=1 ∨ z= -1) : tri z a b c=1+a*b*c*t^3 := by
    rcases hz with rfl|rfl <;> dsimp only [tri,E] <;> ring
  have four z (a b c d : ℝ) (hz : z=1 ∨ z= -1) : sq z a b c d=1+a*b*c*d*t^4 := by
    rcases hz with rfl|rfl <;> dsimp only [sq,E] <;> ring
  have form s r : Z s r=(1+s*A*t^3)*(1+r*B*t^4) := by
    dsimp only [Z,E]; rw [three 1 _ _ _ (Or.inl rfl),three (-1) _ _ _ (Or.inr rfl),
      four 1 _ _ _ _ (Or.inl rfl),four (-1) _ _ _ _ (Or.inr rfl)]; dsimp only [A,B]; ring
  refine ⟨form,?_⟩; intro pa pb lt1 lt2 s r S R hs hr hS hR
  let x := A*t^3; let y := B*t^4
  have px : 0<x := mul_pos pa (pow_pos pt _); have py : 0<y := mul_pos pb (pow_pos pt _)
  have blind : x=y ↔ t=A/B := by
    rw [eq_div_iff pb.ne']; dsimp only [x,y]; constructor
    · intro z; apply mul_right_cancel₀ (pow_pos pt 3).ne'; linear_combination -z
    · intro z; linear_combination -t^3*z
  have sig v (pv : v^2=(1:ℝ)) : v=1 ∨ v= -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using pv : v^2=(1:ℝ)^2)
  rw [form,form,←blind]; simp only [mul_assoc]; change (1+s*x)*(1+r*y)=(1+S*x)*(1+R*y) ↔ _
  have xx : 0<x*(1-y) := mul_pos px (sub_pos.mpr lt2)
  have yy : 0<y*(1-x) := mul_pos py (sub_pos.mpr lt1)
  have xx' : 0<x*(1+y) := mul_pos px (by linarith only [py])
  have yy' : 0<y*(1+x) := mul_pos py (by linarith only [px])
  rcases sig s hs with rfl|rfl <;> rcases sig r hr with rfl|rfl <;>
    rcases sig S hS with rfl|rfl <;> rcases sig R hR with rfl|rfl <;>
    norm_num <;> (try constructor) <;> intro z <;>
      nlinarith [xx,yy,xx',yy',px,py,show x<1 from lt1,show y<1 from lt2]

end MathlibExt.Probability
