/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SilhouetteEdges

/-! Each projected side lifts uniquely for a full-dimensional polytope and an admissible unit view,
whereas reversing the view preserves the sign criterion without either hypothesis. -/

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open MathlibExt.Geometry.EquiprojectivePolyhedraWanted
open MathlibExt.Geometry.CompensatingEdgeFacePairsWanted (IsPolyEdge)
open MathlibExt.Geometry.SilhouetteEdgesWanted
open scoped InnerProductSpace

example (P : ConvexPolytope 3) (u : E 3) (hP : P.IsFullDim) (hu : IsAdmissible P u)
    (s : Set (E 3)) (hs : s ∈ sides P u) : ∃! e, IsPolyEdge P e ∧ proj u '' e = s := by
  obtain ⟨hiff, hbij⟩ := silhouette_edges P u hP hu
  obtain ⟨e, he, hes⟩ := hbij.surjOn hs
  refine ⟨e, ⟨he.1, hes⟩, ?_⟩
  rintro f ⟨hf, hfs⟩
  exact hbij.injOn ⟨hf, (hiff f hf).mp (hfs.symm ▸ hs)⟩ he (hfs.trans hes.symm)

example (P : ConvexPolytope 3) (u : E 3) (e : Set (E 3)) :
    HasOppositeIncidentFacets P (-u) e ↔ HasOppositeIncidentFacets P u e := by
  simp only [HasOppositeIncidentFacets, inner_neg_left, neg_mul_neg]
