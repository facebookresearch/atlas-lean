/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1090.lean` (google-deepmind/formal-conjectures, commit
4e69891d4cf600e72107fb8a41927fa323465f5d):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1090
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.ErdosProblem1090Wanted

/-! Source record `FC-ErdosProblem1090`, ported from FormalConjectures
`ErdosProblems/1090.lean` (`theorem erdos_1090`) and checked against
erdosproblems.com/1090. The `answer(True)` wrapper is dropped; the unused
hypothesis is anonymous. Status: resolved true (Graham–Selfridge;
Hunter via Hales–Jewett; formalized in Lean). -/

/-- Finite planar sets with monochromatic collinear `k`-sets in every
2-colouring. -/
def conjecture : Prop :=
  ∀ (k : ℕ), ∀ (_ : 3 ≤ k),
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c

/--
Resolved true: The site records 'yes' (Graham-Selfridge for k = 3; Hunter: a generic projection
of [k]^n into R^2 works, by Hales-Jewett), and the database status is 'proved (Lean)'. The Lean
target (S of collinear points with |S| >= k, A ∩ affineSpan S ⊆ S, S monochromatic) matches the
source's 'a line containing at least k points of A, all the same colour'. The Hales-Jewett
argument checks out: a generic projection keeps each combinatorial line's k points collinear and
puts no other grid point on that line. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: T. F. Bloom, Erdos Problem #1090 (accessed
26 Nov 2026), https://www.erdosproblems.com/1090; formal proof linked from formal-conjectures
erdos_1090,
https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1090.lean. Moved
from `OpenConjectures/Geometry/ErdosProblem1090`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.ErdosProblem1090Wanted
