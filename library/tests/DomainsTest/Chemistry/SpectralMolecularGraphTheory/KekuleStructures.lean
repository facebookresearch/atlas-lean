/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.SpectralMolecularGraphTheory.KekuleStructures

/-!
# Kekulé structures and plane drawings: tests

The single edge $K_2$, with one vertex in each part, has exactly one Kekulé structure, of sign
$1$, for every labeling of the parts; and the drawing of a single vertex at the origin has the
origin as its point set.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.KekuleStructures

open Domains.Chemistry.SpectralMolecularGraphTheory

private theorem K2_perm_spec (ePos : Fin 1 ≃ {v // v ∈ ({0} : Finset (Fin 2))})
    (eNeg : Fin 1 ≃ {v // v ∉ ({0} : Finset (Fin 2))}) (σ : Equiv.Perm (Fin 1)) :
    Equiv.Perm.sign σ = 1 ∧
      ∀ i : Fin 1, (⊤ : SimpleGraph (Fin 2)).Adj (ePos i).1 (eNeg (σ i)).1 := by
  refine ⟨by simp [Subsingleton.elim σ 1], fun i => ?_⟩
  have h1 := (ePos i).2
  have h2 := (eNeg (σ i)).2
  rw [SimpleGraph.top_adj]
  intro h
  rw [h] at h1
  exact h2 h1

/-- For every labeling of the parts, $K_2$ has one Kekulé structure of sign $1$ and none of sign
$-1$. -/
private theorem K2_kekuleSignCount (ePos : Fin 1 ≃ {v // v ∈ ({0} : Finset (Fin 2))})
    (eNeg : Fin 1 ≃ {v // v ∉ ({0} : Finset (Fin 2))}) :
    kekuleSignCount ⊤ ePos eNeg 1 = 1 ∧ kekuleSignCount ⊤ ePos eNeg (-1) = 0 := by
  constructor
  · rw [kekuleSignCount, Finset.filter_true_of_mem (fun σ _ => K2_perm_spec ePos eNeg σ)]
    simp
  · rw [kekuleSignCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    rw [(K2_perm_spec ePos eNeg σ).1] at h
    exact absurd h.1 (by decide)

/-- The drawing of the graph with one vertex and no edges at the origin. -/
private def pointDrawing : PlaneDrawing (⊥ : SimpleGraph (Fin 1)) where
  pos _ := 0
  arc e := absurd e.2 (by simp)
  pos_injective a b _ := Subsingleton.elim a b
  arc_continuous e := absurd e.2 (by simp)
  arc_injective e := absurd e.2 (by simp)
  arc_endpoints e := absurd e.2 (by simp)
  arc_avoids_vertices e := absurd e.2 (by simp)
  arcs_meet_at_ends e := absurd e.2 (by simp)

/-- The point set of that drawing is the origin. -/
private theorem pointDrawing_image : pointDrawing.image = {0} := by
  have : IsEmpty (⊥ : SimpleGraph (Fin 1)).edgeSet := ⟨fun e => absurd e.2 (by simp)⟩
  ext z
  simp [PlaneDrawing.image, pointDrawing]

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.KekuleStructures
