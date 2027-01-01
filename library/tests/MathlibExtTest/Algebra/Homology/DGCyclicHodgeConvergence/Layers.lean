/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Layers

/-!
# Extensions of two shifted summands
-/

open CategoryTheory Limits
open MathlibExt.DGSource DGTwistedObject
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

universe u

variable {k : Type u} [CommRing k] {E : DGCat k}

private noncomputable abbrev term (x : E) (t : ℤ) : TwistedCells E :=
  ofObj k ((DGAdditiveClosure.embedding k).obj (⟨x, t⟩ : DGShiftClosure E))

example (F : EnrichedFunctor (Cochains k) (TwistedCells E) (Cochains k))
    (base : ∀ x : E, ∃ b : ℤ, ∀ n : ℤ, b < n →
      IsZero ((F.obj ((rawCellEmbedding E).obj x)).homology n))
    (x y : E) (s t : ℤ) (g : DGHom k 1 (term y t) (term x s)) (hg : dgDifferential k 1 g = 0) :
    ∃ b : ℤ, ∀ n : ℤ, b < n →
      IsZero ((F.obj (extension (term x s) (term y t) g hg)).homology n) :=
  bounded_twisted F base _
    ((isOneSided_ofObj _).extension (isOneSided_ofObj _) hg)
