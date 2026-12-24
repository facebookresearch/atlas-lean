/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SphereDiskAttachment

open SphereDiskAttachment Topology Metric Set AlgebraicTopology ContinuousMap

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "D" => Metric.closedBall (0 : ℂ) 1

variable {n : ℕ} (f : Fin n → C(Circle, S)) (p : S)

example (i : Fin n) (z : Circle) : disk f i ⟨z.val, sphere_subset_closedBall z.property⟩ =
    original f (f i z) := attaching f i z
example (i : Fin n) : disk f i 0 ∉ range (original f) := (interior_disks f i 0 (by simp)).1
example (i j : Fin n) : disk f i 0 = disk f j 0 ↔ i = j := by
  simpa using (interior_disks f i 0 (by simp)).2 j 0
example : IsEmbedding (original f) := old_embedding f
example (i : Fin n) : leaf p i p = first n p p := common p i
example : summand n p 0 = first n p := first_summand p
example (i : Fin n) : summand n p i.succ = leaf p i := other_summand p i

example (y : S) : constantAttachment n p (original (fun _ : Fin n ↦ const Circle p) y) =
    first n p y := constant_base p y
example (i : Fin n) (d : D) : constantAttachment n p (disk (fun _ : Fin n ↦ const Circle p) i d) =
    leaf p i (diskBoundaryQuotientSphere ℂ (by simp [Complex.finrank_real_complex]) p
      (Quotient.mk _ d)) := constant_disk p i d
example (i : Fin n) (d : D) : (constantAttachment n p).symm
    (leaf p i (diskBoundaryQuotientSphere ℂ (by simp [Complex.finrank_real_complex]) p
      (Quotient.mk _ d))) = disk (fun _ : Fin n ↦ const Circle p) i d := by
  exact (constantAttachment n p).symm_apply_eq.mpr (constant_disk p i d).symm
example (f : Fin 0 → C(Circle, S)) (y : S) : emptyAttachment f (original f y) = y :=
  empty_original f y

example {Z : Type} [TopologicalSpace Z] (a : Fin (n + 1) → C(S, Z)) :
    (∃! g : C(wedge n p, Z), ∀ j y, g (summand n p j y) = a j y) ↔ ∀ j, a j p = a 0 p :=
  wedge_family p a
example {Z : Type} [TopologicalSpace Z] (a : C(S, Z)) (d : Fin n → C(D, Z))
    (h : ∀ i z, a (f i z) = d i ⟨z.val, sphere_subset_closedBall z.property⟩) :
    ∃! g : C(space f, Z), (∀ y, g (original f y) = a y) ∧ ∀ i x, g (disk f i x) = d i x :=
  attachment_maps f a d h
example : ∃ e : space f ≃ₕ wedge n p,
    (∀ y, e (original f y) = first n p y) ∧ (∀ y, e.symm (first n p y) = original f y) ∧
    (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun) (range (original f)) ∧
    (ContinuousMap.id _).HomotopicRel (e.toFun.comp e.invFun) (range (first n p)) :=
  relative_wedge f p
example (g : C(Circle, S)) : Nonempty (space (fun _ : Fin 2 ↦ g) ≃ₕ wedge 2 p) := by
  obtain ⟨e, _⟩ := relative_wedge (fun _ : Fin 2 ↦ g) p
  exact ⟨e⟩
