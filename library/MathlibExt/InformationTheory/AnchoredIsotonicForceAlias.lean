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

/-- **The anchor force of an ordered triple hides a common outer knot and nothing else.**
Fit three ordered levels to observations $x,y,z$ with positive squared-loss weights $a,b,a$.
When the middle fit is pinned at $t$, the outer fits are clipped to the appropriate sides of
$t$. The half-slope of the resulting loss is $b(t-y)-a(x-t)_++a(t-z)_+$, where
$u_+=\max(0,u)$. Two data triples give identical forces at every anchor exactly when they
coincide, or when each triple has equal outer observations and both have the same value of
$ax+by$. This includes the cancellation of the two bends at an unknown common outer level.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses squared-loss estimation with a fixed design.
Proved here: the full ambiguity of the force curve under a middle order constraint.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem anchored_isotonic_force_alias (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x y z u v w : ℝ) :
    let F := fun l m r t : ℝ => b*(t-m)-a*max 0 (l-t)+a*max 0 (t-r)
    (∀ t,F x y z t=F u v w t) ↔
      (x=u ∧ y=v ∧ z=w) ∨ (x=z ∧ u=w ∧ a*x+b*y=a*u+b*v) := by
  intro F; let H := fun l r t : ℝ => max 0 (t-r)-max 0 (t-l)
  have form l m r t : F l m r t=(a+b)*t-(a*l+b*m)+a*H l r t := by
    dsimp only [F,H]; rcases le_total l t with c|c
    · rw [max_eq_left (sub_nonpos.mpr c),max_eq_right (sub_nonneg.mpr c)]; ring
    · rw [max_eq_right (sub_nonneg.mpr c),max_eq_left (sub_nonpos.mpr c)]; ring
  have before l r t (s : t≤min l r) : H l r t=0 := by
    dsimp only [H]; rw [max_eq_left (sub_nonpos.mpr (s.trans (min_le_right _ _))),
      max_eq_left (sub_nonpos.mpr (s.trans (min_le_left _ _))),sub_self]
  have after l r t (s : max l r≤t) : H l r t=l-r := by
    dsimp only [H]; rw [max_eq_right (sub_nonneg.mpr ((le_max_right _ _).trans s)),
      max_eq_right (sub_nonneg.mpr ((le_max_left _ _).trans s))]; ring
  have zero l r (ne : l≠r) t : H l r t=0 ↔ t≤min l r := by
    refine ⟨?_,before _ _ _⟩; intro e; dsimp only [H] at e
    by_contra! c; rcases lt_or_gt_of_ne ne with i|i
    · rw [min_eq_left i.le] at c; rw [max_eq_right (sub_nonneg.mpr c.le)] at e
      rcases le_total t r with h|h
      · rw [max_eq_left (sub_nonpos.mpr h)] at e; linarith only [c,e]
      · rw [max_eq_right (sub_nonneg.mpr h)] at e; linarith only [i,e]
    · rw [min_eq_right i.le] at c; rw [max_eq_right (sub_nonneg.mpr c.le)] at e
      rcases le_total t l with h|h
      · rw [max_eq_left (sub_nonpos.mpr h)] at e; linarith only [c,e]
      · rw [max_eq_right (sub_nonneg.mpr h)] at e; linarith only [i,e]
  constructor
  · intro eq; let lo := min (min x z) (min u w); let hi := max (max x z) (max u w)
    have low := eq lo; rw [form,form,before _ _ _ (min_le_left _ _),
      before _ _ _ (min_le_right _ _)] at low
    have off : a*x+b*y=a*u+b*v := by linarith only [low]
    have same t : H x z t=H u w t := by
      have g := eq t; rw [form,form,off] at g; apply mul_left_cancel₀ ha.ne'; linarith only [g]
    have delta := same hi
    rw [after _ _ _ (le_max_left _ _),after _ _ _ (le_max_right _ _)] at delta
    by_cases col : x=z
    · exact Or.inr ⟨col,by linarith only [col,delta],off⟩
    have ne : u≠w := by intro e; apply col; linarith only [delta,e]
    have knot : min x z=min u w := by
      apply le_antisymm
      · apply (zero _ _ ne _).mp; rw [←same]; exact before _ _ _ le_rfl
      · apply (zero _ _ col _).mp; rw [same]; exact before _ _ _ le_rfl
    have xu : x=u := by
      rcases le_total x z with e|e
      · rwa [min_eq_left e,min_eq_left (by linarith only [delta,e] : u≤w)] at knot
      · rw [min_eq_right e,min_eq_right (by linarith only [delta,e] : w≤u)] at knot
        linarith only [knot,delta]
    exact Or.inl ⟨xu,by rw [xu] at off; apply mul_left_cancel₀ hb.ne'; linarith only [off],
      by linarith only [xu,delta]⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩) t
    · rfl
    · rw [form,form,h]; simp only [H,sub_self]

end InformationTheory
