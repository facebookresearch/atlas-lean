/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ZeroDivisorGraph.ArtinianOfAnnihilator
import Mathlib.Data.ZMod.Basic

/-! # Principal ideals of zero divisors modulo six and four -/

open ZeroDivisorGraph

/-- In $\mathbb Z/6$, three kills the ideal of two but two does not. -/
example :
    let I := Ideal.span {(2 : ZMod 6)}
    (3 : ZMod 6) ∈ I.annihilator ∧ (2 : ZMod 6) ∉ I.annihilator ∧ IsArtinianRing (ZMod 6) := by
  have : Nontrivial (ZMod 6) := ZMod.nontrivial_iff.mpr (by decide)
  let x : Vertex (ZMod 6) :=
    ⟨2, by decide, notMem_nonZeroDivisors_iff_left.mpr ⟨3, by decide, by decide⟩⟩
  refine ⟨(Submodule.mem_annihilator_span_singleton _ _).mpr (by decide), ?_,
    x.isArtinianRing_of_span_and_annihilator (by apply isArtinian_of_finite)
      (by apply isArtinian_of_finite)⟩
  exact mt (Submodule.mem_annihilator_span_singleton _ _).mp (by decide)

/-- The generator in $\mathbb Z/4$ annihilates its own principal ideal. -/
example : (2 : ZMod 4) ∈ (Ideal.span {(2 : ZMod 4)}).annihilator ∧ IsArtinianRing (ZMod 4) := by
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  let x : Vertex (ZMod 4) :=
    ⟨2, by decide, notMem_nonZeroDivisors_iff_left.mpr ⟨2, by decide, by decide⟩⟩
  exact ⟨(Submodule.mem_annihilator_span_singleton _ _).mpr (by decide),
    x.isArtinianRing_of_span_and_annihilator (by apply isArtinian_of_finite)
      (by apply isArtinian_of_finite)⟩
