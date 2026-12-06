/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

public section

namespace Cslib.MachineLearning.PACLearning

/-- For positive `k` and `d`, a `k`-pseudo-cube is a finite nonempty subset of `Y^d` in which
each vector has at least `k` other members agreeing with it off each chosen coordinate. The
predicate is false if either parameter is zero. -/
def IsKPseudoCube {Y : Type*} (k d : ℕ) (B : Set (Fin d → Y)) : Prop :=
  1 ≤ k ∧ 1 ≤ d ∧ B.Finite ∧ B.Nonempty ∧
    ∀ b ∈ B, ∀ i : Fin d,
      k ≤ {b' | b' ∈ B ∧ b' ≠ b ∧ ∀ j : Fin d, j ≠ i → b' j = b j}.ncard

/-- Project every hypothesis onto the coordinates of a tuple. -/
def tupleProjection {X Y : Type*} {d : ℕ} (H : ConceptClass X Y)
    (x : Fin d → X) : Set (Fin d → Y) :=
  (fun h i => h (x i)) '' H

/-- For positive `k`, the empty tuple is shattered exactly when the class is nonempty, and a
tuple of positive length `d` is shattered exactly when its projection contains a `k`-pseudo-cube
of dimension `d`. No tuple is shattered for `k = 0`. -/
def KDSShatters {X Y : Type*} {d : ℕ} (k : ℕ) (H : ConceptClass X Y)
    (x : Fin d → X) : Prop :=
  1 ≤ k ∧ ((d = 0 ∧ H.Nonempty) ∨
    ∃ B : Set (Fin d → Y), B ⊆ tupleProjection H x ∧ IsKPseudoCube k d B)

/-- The supremum of shattered tuple lengths, retaining infinity for unbounded
lengths and returning zero when no positive length is shattered. -/
noncomputable def kDSDimension {X Y : Type*} (k : ℕ) (H : ConceptClass X Y) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ x : Fin d → X, KDSShatters k H x), (d : ℕ∞)

end Cslib.MachineLearning.PACLearning
