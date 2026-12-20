/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryEvaluation

/-!
# Reindexing exact-family boundaries

Precomposition by an arbitrary indexing functor preserves exactness pointwise. The
coefficient boundary comparison for this precomposition is consequently the canonical
boundary of the reindexed sequence. No equivalence or finality of the index change is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vK uK vJ uJ vE uE

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {S : ComposableArrows (J ⥤ E) 3} (hS : S.Exact) (R : K ⥤ J)

local notation "P" => (Functor.whiskeringLeft K J E).obj R

/-- Arbitrary reindexing preserves the exact family sequence. -/
theorem fourTermReindex_exact : (S ⋙ P).Exact := by
  apply (exact_iff_evaluation (S ⋙ P)).2
  intro k
  exact (exact_iff_evaluation S).1 hS (R.obj k)

/-- Reindexing transports the universal boundary to its canonical reindexed boundary chart. -/
theorem fourTermBoundaryTransport_reindex :
    hS.fourTermBoundaryTransport P = (hS.fourTermReindex_exact R).fourTermBoundaryIso.hom := by
  apply (cancel_mono (kernel.ι (P.map (S.map' 2 3)))).1
  apply (cancel_epi (cokernel.π (P.map (S.map' 0 1)))).1
  rw [← Category.assoc, hS.fourTermBoundaryTransport_π_ι,
    (hS.fourTermReindex_exact R).fourTermBoundaryIso_π_ι]

/-- The universal reindexing comparison is invertible by the earned boundary chart. -/
theorem fourTermBoundaryTransport_reindex_isIso : IsIso (hS.fourTermBoundaryTransport P) := by
  rw [hS.fourTermBoundaryTransport_reindex]
  infer_instance

end CategoryTheory.ComposableArrows.Exact
