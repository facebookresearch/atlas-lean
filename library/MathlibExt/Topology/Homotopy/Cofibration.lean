/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# The homotopy extension property

The inclusion of a subspace is a cofibration if every homotopy of a map on the
subspace extends to a homotopy of the given map on the ambient space. We use the
product convention of `ContinuousMap.Homotopy`, with time as the first coordinate.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0, “The Homotopy Extension Property”, p. 14.
-/

open scoped unitInterval

universe u v

/-- A subspace `A` of `X` has the homotopy extension property if, for any target space `Y`,
a continuous map `f : X → Y`, and a continuous homotopy `h` on `I × A` starting at the
restriction of `f`, there is a continuous homotopy on `I × X` starting at `f` and restricting
to `h` at every time. Such a subspace inclusion is called a cofibration. -/
@[expose] public def Set.HasHomotopyExtensionProperty {X : Type u} [TopologicalSpace X]
    (A : Set X) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] (f : ContinuousMap X Y)
    (h : ContinuousMap (I × A) Y),
    (∀ a : A, h (0, a) = f a.val) →
      ∃ H : ContinuousMap (I × X) Y,
        (∀ x : X, H (0, x) = f x) ∧ ∀ (t : I) (a : A), H (t, a.val) = h (t, a)
