/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan

universe u

-- A small source and a large target still admit a span in the target universe.
example {k : Type u} [CommRing k] {C : Type u} {D : Type (u + 1)}
    [DGCategory k C] [DGCategory k D] (F : EnrichedFunctor (Cochains k) C D)
    (hF : F.IsQuasiEquivalence) (y : D) :
    ∃ (E : Type (u + 1)) (_ : DGCategory k E) (s : EnrichedFunctor (Cochains k) C E)
      (q : EnrichedFunctor (Cochains k) E D), s.comp (Cochains k) q = F ∧
      q.IsQuasiFullyFaithful ∧ ∃ z, q.obj z = y := by
  obtain ⟨E, hE, _, q, s, _, hs, _, _, _, hq, ho, _⟩ := exists_span F hF
  exact ⟨E, hE, s, q, hs, hq, ho y⟩
