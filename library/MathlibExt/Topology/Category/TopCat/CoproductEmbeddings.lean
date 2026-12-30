/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author : @toskua
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Products

@[expose] public section

open CategoryTheory Limits Topology

universe v u

namespace TopCat

variable {ι : Type v} {F G : ι → TopCat.{max v u}} (φ : ∀ i, F i ⟶ G i)

/-- An arbitrary coproduct of TopCat morphisms whose underlying functions are embeddings
induces an embedding on `Limits.Sigma.map`. Proved by conjugating the standard
`Topology.isEmbedding_sigmaMap` with the canonical `TopCat.sigmaIsoSigma` homeomorphisms. -/
theorem isEmbedding_sigmaMap (h : ∀ i, IsEmbedding (φ i)) :
    IsEmbedding (Limits.Sigma.map φ) := by
  let m : TopCat.of (Σ i, F i) ⟶ TopCat.of (Σ i, G i) :=
    TopCat.ofHom ⟨Sigma.map id fun i => φ i, Continuous.sigma_map fun i => (φ i).hom.continuous⟩
  have hm : IsEmbedding m :=
    (Topology.isEmbedding_sigmaMap (τ := (G ·)) Function.injective_id).mpr h
  have h_eq : Limits.Sigma.map φ = (sigmaIsoSigma F).hom ≫ m ≫ (sigmaIsoSigma G).inv := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_map, ← Category.assoc, sigmaIsoSigma_hom_ι]
    ext x
    exact (sigmaIsoSigma_inv_apply G i (φ i x)).symm
  rw [h_eq]
  exact (homeoOfIso (sigmaIsoSigma G).symm).isEmbedding.comp
    (hm.comp (homeoOfIso (sigmaIsoSigma F)).isEmbedding)

end TopCat
