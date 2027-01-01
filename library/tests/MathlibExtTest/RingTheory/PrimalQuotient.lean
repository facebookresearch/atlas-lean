/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PrimalQuotient
import MathlibExt.RingTheory.ZeroDivisorGraph

open PrimalQuotient

variable {R : Type*} [CommRing R] [Nontrivial R]

-- A nonzero prime ideal is primal with itself as the specified prime.
example (I : Ideal R) (hi : I ≠ ⊥) (hp : I.IsPrime) : primal I I hi hp.ne_top hp le_rfl := by
  apply (rules I I hi hp.ne_top hp le_rfl).2.2.2.mpr
  intro x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (hp.mem_or_mem hxy).resolve_right hy
  · exact fun hx => ⟨1, hp.one_notMem, by rwa [mul_one]⟩

-- Zero belongs to the divisor set but is not a vertex of the zero-divisor graph.
example (I Q : Ideal R) (hi : I ≠ ⊥) (hp : I ≠ ⊤) (hq : Q.IsPrime) (hle : I ≤ Q) :
    (0 : R ⧸ I) ∈ divisors I ∧ ¬ ∃ v : ZeroDivisorGraph.Vertex (R ⧸ I), v.val = 0 := by
  refine ⟨(rules I Q hi hp hq hle).2.2.1, ?_⟩
  rw [ZeroDivisorGraph.exists_vertex_iff]
  simp
