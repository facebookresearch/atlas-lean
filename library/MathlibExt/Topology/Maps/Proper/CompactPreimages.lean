/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.Compact

/-!
# Properness by compact inverse images

The compact-preimage convention makes sense without separation or local compactness
assumptions. It is the condition on the right of `isProperMap_iff_isCompact_preimage`,
not a definition of Mathlib's `IsProperMap` for arbitrary spaces.
-/

@[expose] public section

/-- A map $f : X \to Y$ between topological spaces is proper in the compact-preimage sense
if it is continuous and, for every compact $K \subseteq Y$, the set $f^{-1}(K)$ is compact
in $X$.

Source: ATLAS, *Properness by compact inverse images*, citing
[Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §1.4, Definition 1.4.3,
p. 33)][lebl2026scv] (not read; unverified). -/
def IsProperMapByCompactPreimages {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∀ ⦃K : Set Y⦄, IsCompact K → IsCompact (f ⁻¹' K)
