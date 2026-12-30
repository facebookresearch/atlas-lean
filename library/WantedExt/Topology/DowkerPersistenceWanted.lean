/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.Basic
public import MathlibExt.Topology.TDA.Dowker

/-!
# Functorial Dowker persistence of two finite point clouds

The row and column filtrations use the same cross-distances in opposite orders. The functorial
Dowker theorem compares their realizations, their persistent homology and their barcodes. Below
the smallest cross-distance both complexes are empty. If either cloud is empty, both complexes
are empty at every scale.

## References

* [S. Chowdhury and F. Mémoli, *A functorial Dowker theorem and persistent homology of asymmetric
  networks* (Theorem 3 and Corollary 20)][chowdhury2018dowkerv3].
* [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application to
  the Tumor Microenvironment* (§4, Theorem 2)][stolz2024relational].
-/

@[expose] public section

open CategoryTheory AlgebraicTopology MetaMathlibExt MathlibExt.Topology.TDA

universe u

namespace MathlibExt.Topology.DowkerPersistence

/-- **Functorial Dowker persistence.** For finite subsets `U, V` of a metric space, let `X, Y`
be the realized Dowker filtrations of the cross-distance matrix and its transpose. There are
families `f r : X r ⟶ Y r` and `g r : Y r ⟶ X r` which are homotopy inverse at every real `r`.
For every `r ≤ s`, the two maps from `X r` to `Y s` obtained using `f` and the inclusions are
homotopic. For every field `F` and degree `k`, the maps induced by this same `f` are the
components of an isomorphism in singular homology with coefficients in `F`. There is a barcode
`D` such that a barcode is a degree-`k` diagram for either module exactly when it equals `D`.

Source: [S. Chowdhury and F. Mémoli, *A functorial Dowker theorem and persistent homology of
asymmetric networks* (§1.4, Theorem 3, §5.1 and Corollary 20)][chowdhury2018dowkerv3]. For nonempty
relations, the proof chooses an equivalence for each relation. Across inclusions, the witness
choices give contiguous maps, so one family `f` induces the comparison over every field.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§4, Theorem 2)][stolz2024relational] states the diagram equality
for two point clouds with coefficients in the two-element field. -/
theorem_wanted functorial_dowker_persistence {M : Type u} [MetricSpace M] (U V : Finset M) :
    let d : (↥U) → (↥V) → ℝ := fun u v => dist (u : M) (v : M)
    let X := dowkerFiltration d
    let Y := dowkerFiltration (fun v u => d u v)
    ∃ (f : ∀ r, X.obj r ⟶ Y.obj r) (g : ∀ r, Y.obj r ⟶ X.obj r),
      (∀ r, (f r ≫ g r).hom.Homotopic (ContinuousMap.id (X.obj r)) ∧
        (g r ≫ f r).hom.Homotopic (ContinuousMap.id (Y.obj r))) ∧
      (∀ (r s : ℝ) (hrs : r ≤ s),
        (X.map (homOfLE hrs) ≫ f s).hom.Homotopic (f r ≫ Y.map (homOfLE hrs)).hom) ∧
      ∀ (F : Type u) [Field F] (k : ℕ),
        let H : TopCat.{u} ⥤ ModuleCat.{u} F :=
          (singularHomologyFunctor (ModuleCat.{u} F) k).obj (ModuleCat.of F F)
        (∃ e : (X ⋙ H) ≅ (Y ⋙ H), ∀ r, e.hom.app r = H.map (f r)) ∧
        ∃ D : Barcode, ∀ E : Barcode,
          (IsDegreeDiagram (X ⋙ H) k E ↔ E = D) ∧ (IsDegreeDiagram (Y ⋙ H) k E ↔ E = D)

end MathlibExt.Topology.DowkerPersistence
