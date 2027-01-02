/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GeodesicTriangleDimension

/-! # High-dimensional triangles in orthant spaces and tree space -/

namespace DomainsTest.Biology.Phylogenetics.GeodesicTriangleDimension

open WantedExt.Biology.GeodesicTriangleDimensionWanted

example : ∃ a b c : UltrametricTree 8,
    DimensionAtLeast NestedOrDisjoint (geodesicTriangle NestedOrDisjoint a b c) 3 :=
  (exists_high_dimensional_geodesic_triangles 3 (by decide)).2

example : ∃ (n : ℕ) (R : Fin n → Fin n → Prop), OrthantDimension R 6 ∧
    ∃ a b c : OrthantPoint (Fin n) R, ContainsSimplex R (geodesicTriangle R a b c) 3 := by
  obtain ⟨n, R, _, hdim, htri⟩ := (exists_high_dimensional_geodesic_triangles 3 (by decide)).1
  exact ⟨n, R, hdim, htri⟩

end DomainsTest.Biology.Phylogenetics.GeodesicTriangleDimension
