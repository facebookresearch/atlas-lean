/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AmalgamatedDuplication
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Ideal.Span

/-!
# Tests for the amalgamated duplication of a ring along an ideal

* The pairs $(r, r + i)$ with $i \in I$ lie in $R \bowtie I$.
* Along the zero ideal, $R \bowtie I$ is the diagonal, the bottom subalgebra; along the unit ideal,
  it is all of $R \times R$.
* The algebra map is the diagonal map $r \mapsto (r, r)$.
* Over $\mathbb{Z}$ along $(2)$: $(1, 3)$ lies in $\mathbb{Z} \bowtie (2)$ and $(1, 2)$ does not.
-/

namespace MathlibExtTest.RingTheory.AmalgamatedDuplication

open Ideal

variable {R : Type*} [CommRing R]

/-- The pairs `(r, r + i)` with `i ∈ I` lie in the amalgamated duplication. -/
example (I : Ideal R) (r i : R) (hi : i ∈ I) : (r, r + i) ∈ amalgamatedDuplication I := by
  simpa [mem_amalgamatedDuplication] using hi

/-- Along the zero ideal, the amalgamated duplication is the diagonal, the bottom
subalgebra. -/
example : amalgamatedDuplication (⊥ : Ideal R) = ⊥ := by
  ext p
  rw [mem_amalgamatedDuplication, Submodule.mem_bot, sub_eq_zero, Algebra.mem_bot]
  constructor
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩
  · rintro ⟨r, rfl⟩
    rfl

/-- Along the unit ideal, the amalgamated duplication is all of `R × R`. -/
example : amalgamatedDuplication (⊤ : Ideal R) = ⊤ := by
  ext p
  simp [mem_amalgamatedDuplication]

/-- The algebra map is the diagonal map. -/
example (I : Ideal R) (r : R) :
    (algebraMap R (amalgamatedDuplication I) r : R × R) = (r, r) :=
  coe_algebraMap_amalgamatedDuplication I r

/-- Over `ℤ` along `(2)`, the pair `(1, 3)` lies in the amalgamated duplication. -/
example : ((1, 3) : ℤ × ℤ) ∈ amalgamatedDuplication (Ideal.span {(2 : ℤ)}) := by
  rw [mem_amalgamatedDuplication, Ideal.mem_span_singleton]
  decide

/-- Over `ℤ` along `(2)`, the pair `(1, 2)` does not lie in the amalgamated duplication. -/
example : ((1, 2) : ℤ × ℤ) ∉ amalgamatedDuplication (Ideal.span {(2 : ℤ)}) := by
  rw [mem_amalgamatedDuplication, Ideal.mem_span_singleton]
  decide

end MathlibExtTest.RingTheory.AmalgamatedDuplication
