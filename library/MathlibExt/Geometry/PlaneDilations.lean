/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import MathlibExt.Geometry.ProjectiveCompletionAffinePlane

/-!
# Dilatations of an affine plane

The direction of a pair of distinct points is the parallel class of their joining line.
We use incidence alone, without choosing coordinates or requiring the plane to be finite.
-/

open WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

namespace PlaneDilations

universe u v

/-- A permutation of points is a dilatation if the line joining any two distinct points
is parallel to the line joining their images. We quantify over the two incident lines
rather than choosing a function that assigns a line to a pair. -/
@[expose] public def sends {A : Type u} (L : Type v) [Membership A L] (f : Equiv.Perm A) : Prop :=
  ∀ x y : A, x ≠ y → ∀ l m : L, x ∈ l → y ∈ l → f x ∈ m → f y ∈ m → AffineParallel A L l m

/-- **The group of affine dilatations.** In an affine plane with points `A` and lines `L`,
two distinct points lie on a unique line. Parallel lines are precisely those that coincide
or have no common point. A point permutation satisfies `sends L` when the line through each
pair of distinct points is parallel to the line through their images. Exactly these permutations
form a subgroup, with `f * g` acting by first applying `g` and then `f`.

The incidence clauses are `AffinePlane.line_unique` and the definition of `AffineParallel`.
The equivalence of parallelism comes from `projective_completion_of_affine_plane`.
Multiplication uses `Subgroup.coe_mul` and `Equiv.Perm.mul_apply`.

Source: [M. Mandelkern, *Constructive Coordinatization of Desarguesian Planes*
(arXiv:2402.07382v1, §2, Definitions 2.1 and 2.6, axioms G1–G3 and L1–L2 and Appendix A,
pp. 4–8, 12; §3, Definition 3.1 and Theorems 3.4–3.5,
pp. 14–16)][mandelkern2007coordinatization] (not read; unverified). -/
public theorem isGroup (A : Type u) (L : Type v) [Membership A L] [AffinePlane A L] :
    (∀ x y : A, x ≠ y → ∃! l : L, x ∈ l ∧ y ∈ l) ∧
    (∀ l m : L, AffineParallel A L l m ↔ l = m ∨ ∀ p : A, p ∈ l → p ∈ m → False) ∧
    ∃ H : Subgroup (Equiv.Perm A), (∀ f, f ∈ H ↔ sends L f) ∧
      ∀ f g : H, ∀ x, (f * g).val x = f.val (g.val x) := by
  have par := (projective_completion_of_affine_plane.{u, v, 0, 0}.1 A L).1
  let H : Subgroup (Equiv.Perm A) := {
    carrier := {f | sends L f}
    one_mem' := by
      intro x y hxy l m hx hy hx' hy'
      exact Or.inl ((AffinePlane.line_unique x y hxy).unique ⟨hx, hy⟩ ⟨hx', hy'⟩)
    mul_mem' := by
      intro f g hf hg x y hxy l m hx hy hx' hy'
      have hne := g.injective.ne hxy
      obtain ⟨k, ⟨hxk, hyk⟩, _⟩ := AffinePlane.line_unique (LA := L) (g x) (g y) hne
      exact par.trans (hg x y hxy l k hx hy hxk hyk) (hf _ _ hne k m hxk hyk hx' hy')
    inv_mem' := by
      intro f hf x y hxy l m hx hy hx' hy'
      exact par.symm (hf _ _ (f.symm.injective.ne hxy) m l hx' hy'
        (by simpa using hx) (by simpa using hy)) }
  exact ⟨AffinePlane.line_unique, fun _ _ => Iff.rfl, H, fun _ => Iff.rfl, fun _ _ _ => rfl⟩

end PlaneDilations
