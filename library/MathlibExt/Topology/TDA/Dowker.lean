/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Category.TopCat.Basic
public import MathlibExt.AlgebraicTopology.Barcodes.Basic
public import MathlibExt.Topology.TDA.PersistenceModule
public import MathlibExt.Topology.TDA.RipsCech

/-!
# Dowker complexes and their persistence diagrams

A face of `dowkerComplex d r` has a single column witnessing every one of its rows at threshold
`r`. `dowkerFiltration` realizes the nested complexes as spaces and inclusions. `IsDegreeDiagram`
relates a multiset of bars to an interval decomposition of a real-indexed persistence module.

## References

* [S. Chowdhury and F. Mémoli, *A functorial Dowker theorem and persistent homology of asymmetric
  networks* (§2)][chowdhury2018dowkerv3].
* [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application to
  the Tumor Microenvironment* (§3, Theorem 1; §4, Definition 4)][stolz2024relational].
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MetaMathlibExt

universe u

namespace MathlibExt.Topology.TDA

/-- **Dowker complex at a closed threshold.** For `d : U → V → ℝ` and `r : ℝ`, the faces are
exactly the nonempty finite `σ` in `U` for which some `v : V` satisfies `d u v ≤ r` for every
`u ∈ σ`. In particular, the witness is common to the whole face, even for a singleton.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§4, Definition 4)][stolz2024relational]. Here `d` need not come
from a metric. -/
def dowkerComplex {U : Type u} {V : Type*} (d : U → V → ℝ) (r : ℝ) :
    PreAbstractSimplicialComplex U :=
  nerve fun u => {v | d u v ≤ r}

/-- **Monotonicity in the threshold.** For a real matrix `d`, if `r ≤ s` then
`dowkerComplex d r ≤ dowkerComplex d s` in the face-inclusion order.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§4, Definition 4)][stolz2024relational]. The inclusion is derived
here by keeping the same witness. -/
theorem dowkerComplex_mono {U : Type u} {V : Type*} {d : U → V → ℝ} {r s : ℝ} (hrs : r ≤ s) :
    dowkerComplex d r ≤ dowkerComplex d s :=
  fun _ ⟨hne, v, hv⟩ => ⟨hne, v, fun u hu => le_trans (hv u hu) hrs⟩

/-- **Barycentric realization.** For a pre-abstract simplicial complex `K` on `U`, take the
subtype of the real standard simplex on `U` consisting of finitely supported probability weights
whose support is a face of `K`, with the induced topology when used as a space.

Source: [S. Chowdhury and F. Mémoli, *A functorial Dowker theorem and persistent homology of
asymmetric networks* (§2)][chowdhury2018dowkerv3] use barycentric coordinates for realization.
The subtype model here uses the topology induced by `Convexity.StdSimplex`. -/
abbrev Realization {U : Type u} (K : PreAbstractSimplicialComplex U) :=
  {p : Convexity.StdSimplex ℝ U // p.weights.support ∈ K}

/-- **Realized Dowker filtration.** For `d : U → V → ℝ`, the functor from the real scale order
to topological spaces takes `r` to `Realization (dowkerComplex d r)` and `r ≤ s` to the inclusion
preserving all barycentric coordinates.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§4, Definition 4)][stolz2024relational]. The realization functor
on all real thresholds for an arbitrary real matrix is constructed here. -/
noncomputable def dowkerFiltration {U : Type u} {V : Type*} (d : U → V → ℝ) :
    ℝ ⥤ TopCat.{u} where
  obj r := TopCat.of (Realization (dowkerComplex d r))
  map {r s} h := TopCat.ofHom
    ⟨fun p => ⟨p.val, dowkerComplex_mono (d := d) (leOfHom h) p.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_id _ := by apply TopCat.ext; intro p; rfl
  map_comp _ _ := by apply TopCat.ext; intro p; rfl

/-- **Lifespan of a bar.** A real scale `r` is in the lifespan of `b` exactly when `b.birth ≤ r`
and `(r : WithTop ℝ) < b.death`: the right endpoint is excluded for a finite death and there is
no upper bound for an infinite death.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§3, Theorem 1)][stolz2024relational]. -/
def lifespan (b : PersistenceBar) : Set ℝ :=
  {r | b.birth ≤ r ∧ (r : WithTop ℝ) < b.death}

/-- **Degree diagram of a persistence module.** For a field `F`, a real-indexed module `P`, and
`k : ℕ`, `D` is such a diagram if it is the multiset of a finite family of bars, all of degree
`k`, whose lifespans are order-connected and whose interval modules over `F` have coproduct
isomorphic to `P` as a functor. Repeated bars are counted with multiplicity.

Source: [B. J. Stolz et al., *Relational Persistent Homology for Multispecies Data with Application
to the Tumor Microenvironment* (§3, Theorem 1)][stolz2024relational] use coefficients in the
two-element field. The predicate here allows any coefficient field. -/
def IsDegreeDiagram {F : Type u} [Field F] (P : ℝ ⥤ ModuleCat.{u} F) (k : ℕ) (D : Barcode) : Prop :=
  ∃ (n : ℕ) (b : Fin n → PersistenceBar) (hI : ∀ i, (lifespan (b i)).OrdConnected),
    D = (Finset.univ : Finset (Fin n)).val.map b ∧ (∀ i, (b i).degree = k) ∧
      Nonempty (P ≅ ∐ fun i => intervalModule F (lifespan (b i)) (hI i))

end MathlibExt.Topology.TDA
