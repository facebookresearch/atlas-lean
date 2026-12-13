/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace MetaMathlibExt
namespace WehlerExchanges
public abbrev V := Fin 3→ℚ
private lemma line_apply (x y : V) : dotProduct x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [dotProduct, Fin.sum_univ_succ, add_assoc]
/-- The second equation, of bidegree (2,2). -/
public def quad (x y : V) :=
  let a := x 0; let b := x 1; let c := x 2
  let p := y 0; let q := y 1; let r := y 2
  a^2*(p^2+4*p*q-q^2+7*q*r)+a*b*(3*p^2+3*p*q+r^2)+b^2*(p^2+2*q^2+4*q*r)
    +a*c*(-q^2+5*p*r)+b*c*(-4*q^2-4*p*r)+c^2*(-2*p*q+3*r^2)
/-- For nonzero homogeneous representatives, equality up to scale. Both vectors must be
nonzero for this interpretation; the predicate itself also satisfies `ray 0 0`. -/
public def ray (z v : V) := ∃ a : ℚ,a≠0 ∧ z=a • v
/-- The complete projective fiber while fixing one of the two coordinates. -/
public def fiber (changeX : Bool) (f u v : V) :=
  ∀ z : V,z≠0 → (dotProduct f z=0 ∧ (if changeX then quad z f else quad f z)=0 ↔ ray z u ∨ ray z v)
private def lc (a b : ℚ) (v w : V) := a • v+b • w
private lemma twoRoots (b : Bool) (f u v : V) (c : ℚ) (nc : c ≠ 0)
    (param : ∀ z, dotProduct f z = 0 ↔ ∃ A B : ℚ, z = lc A B u v)
    (res : ∀ A B : ℚ,(if b then quad (lc A B u v) f else quad f (lc A B u v))=c*A*B) : fiber
      b f u v := by
  intro z nz; rw [param]; constructor
  · rintro ⟨⟨a,d,rfl⟩,h⟩; rw [res] at h
    rcases (mul_eq_zero.mp h) with e|e
    · obtain rfl := (mul_eq_zero.mp e).resolve_left nc
      right; refine ⟨d,?_,by simp [lc]⟩; intro en; apply nz; simp [en,lc]
    · subst d; left; refine ⟨a,?_,by simp [lc]⟩; intro en; apply nz; simp [en,lc]
  · rintro (⟨a,_,rfl⟩|⟨a,_,rfl⟩)
    · have e : lc a 0 u v=a • u := by simp [lc]
      rw [←e]; exact ⟨⟨a,0,rfl⟩,(res a 0).trans (by ring)⟩
    · have e : lc 0 a u v=a • v := by simp [lc]
      rw [←e]; exact ⟨⟨0,a,rfl⟩,(res 0 a).trans (by ring)⟩
/-- A primitive homogeneous coordinate in the orbit. -/
public def v0 : V := ![0, 1, 0]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v1 : V := ![0, 0, 1]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v2 : V := ![1, 0, 0]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v3 : V := ![0, 7, 1]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v4 : V := ![1645, -344, 2408]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v5 : V := ![13018431902728, -5643507227848, -9699620833209]
/-- A primitive homogeneous coordinate in the orbit. -/
public def v6 : V := ![21600218654499471942154358751777180689514729155360,
    -30062747592110042040894152784122131949843237405701,
      46482261184792921931932944239297462049545767498792]
private lemma double : fiber false v0 v1 v1 := by
  intro z nz; rw [line_apply]; unfold quad; dsimp [v0,v1]; constructor
  · rintro ⟨h,q⟩; have a : z 1=0 := by linarith
    rw [a] at q; have b : z 0=0 := by nlinarith [sq_nonneg (z 0)]
    have e : z=z 2 • v1 := by funext i; fin_cases i <;> simp [v1,a,b]
    left; exact ⟨z 2,fun h => nz (by rwa [h,zero_smul] at e),e⟩
  · rintro (⟨c,_,rfl⟩|⟨c,_,rfl⟩) <;> simp
private lemma step1 : fiber true v1 v0 v2 := by
  apply twoRoots _ _ _ _ (1) (by norm_num)
  · intro z; constructor
    · intro h
      rw [line_apply] at h
      let a := (z 0*v2 1-z 1*v2 0)/(-1)
      let b := (v0 0*z 1-v0 1*z 0)/(-1)
      refine ⟨a,b,?_⟩; funext j
      have hl : 0*z 0+(0)*z 1+(1)*z 2=0 := h
      fin_cases j <;> dsimp [lc,a,b,v1,v0,v2] <;> linarith
    · rintro ⟨a,b,rfl⟩; rw [line_apply]; dsimp [lc,v1,v0,v2]; ring
  · intro a b; dsimp [quad,lc,v1,v0,v2]; ring
private lemma step2 : fiber false v2 v1 v3 := by
  apply twoRoots _ _ _ _ (49) (by norm_num)
  · intro z; constructor
    · intro h
      rw [line_apply] at h
      let a := (z 1*v3 2-z 2*v3 1)/(-7)
      let b := (v1 1*z 2-v1 2*z 1)/(-7)
      refine ⟨a,b,?_⟩; funext j
      have hl : 1*z 0+(0)*z 1+(0)*z 2=0 := h
      fin_cases j <;> dsimp [lc,a,b,v2,v1,v3] <;> linarith
    · rintro ⟨a,b,rfl⟩; rw [line_apply]; dsimp [lc,v2,v1,v3]; ring
  · intro a b; dsimp [quad,lc,v2,v1,v3]; ring
private lemma step3 : fiber true v3 v2 v4 := by
  apply twoRoots _ _ _ _ (-118336) (by norm_num)
  · intro z; constructor
    · intro h
      rw [line_apply] at h
      let a := (z 0*v4 2-z 2*v4 0)/(2408)
      let b := (v2 0*z 2-v2 2*z 0)/(2408)
      refine ⟨a,b,?_⟩; funext j
      have hl : 0*z 0+(7)*z 1+(1)*z 2=0 := h
      fin_cases j <;> dsimp [lc,a,b,v3,v2,v4] <;> linarith
    · rintro ⟨a,b,rfl⟩; rw [line_apply]; dsimp [lc,v3,v2,v4]; ring
  · intro a b; dsimp [quad,lc,v3,v2,v4]; ring
private lemma step4 : fiber false v4 v3 v5 := by
  apply twoRoots _ _ _ _ (-1432189436908178191369) (by norm_num)
  · intro z; constructor
    · intro h
      rw [line_apply] at h
      let a := (z 1*v5 2-z 2*v5 1)/(-62253838604615)
      let b := (v3 1*z 2-v3 2*z 1)/(-62253838604615)
      refine ⟨a,b,?_⟩; funext j
      have hl : 1645*z 0+(-344)*z 1+(2408)*z 2=0 := h
      fin_cases j <;> dsimp [lc,a,b,v4,v3,v5] <;> linarith
    · rintro ⟨a,b,rfl⟩; rw [line_apply]; dsimp [lc,v4,v3,v5]; ring
  · intro a b; dsimp [quad,lc,v4,v3,v5]; ring
private lemma step5 : fiber true v5 v4 v6 := by
  apply twoRoots _ _ _ _
    (-18769785589480144993910888142438972925768099812138720112098547390889803688411025)
      (by norm_num)
  · intro z; constructor
    · intro h
      rw [line_apply] at h
      let a := (z 1*v6 2-z 2*v6 1)/(56401198354232216089888187085847766790178771653343560)
      let b := (v4 1*z 2-v4 2*z 1)/(56401198354232216089888187085847766790178771653343560)
      refine ⟨a,b,?_⟩; funext j
      have hl : 13018431902728*z 0+(-5643507227848)*z 1+(-9699620833209)*z 2=0 := h
      fin_cases j <;> dsimp [lc,a,b,v5,v4,v6] <;> linarith
    · rintro ⟨a,b,rfl⟩; rw [line_apply]; dsimp [lc,v5,v4,v6]; ring
  · intro a b; dsimp [quad,lc,v5,v4,v6]; ring
end WehlerExchanges
open WehlerExchanges

/-- **Five exact fiber exchanges on Silverman's Wehler surface.**
Write x=[a:b:c] and y=[p:q:r]. The surface is cut out by ap+bq+cr=0 and
Q=a²(p²+4pq−q²+7qr)+ab(3p²+3pq+r²)+b²(p²+2q²+4qr)+ac(−q²+5pr)
+bc(−4q²−4pr)+c²(−2pq+3r²)=0.
At x=[0:1:0] the y-fiber has only [0:0:1], a double root. Starting there, exchange x, y, x, y,
then x. At each step the coordinate not exchanged stays fixed. The new coordinates in order are
[1:0:0], [0:7:1], [1645:−344:2408], [13018431902728:−5643507227848:−9699620833209], and
[a:b:c] with a=21600218654499471942154358751777180689514729155360,
b=−30062747592110042040894152784122131949843237405701,
c=46482261184792921931932944239297462049545767498792.

Each old and new pair spans the whole line of the fixed coordinate. On that line the quadratic
equation reduces to a nonzero multiple of the product of the two parameters, so these are
exactly the two projective roots and exchanging them again reverses the step.

Source: J. H. Silverman, *Dynamics and Canonical Heights on K3 Surfaces with Noncommuting
Involutions*, [slides 2–3 and 18](https://www.math.brown.edu/johsilve/Presentations/K3TalkBanff08.pdf#page=20).
The coordinates and the fiber identifications follow from the two equations. -/
public theorem five_exact_fiber_exchanges_on_silvermans_wehler_surface :
    fiber false v0 v1 v1 ∧ fiber true v1 v0 v2 ∧ fiber false v2 v1 v3 ∧ fiber true v3 v2 v4 ∧
    fiber false v4 v3 v5 ∧ fiber true v5 v4 v6 := ⟨double,step1,step2,step3,step4,step5⟩
end MetaMathlibExt
