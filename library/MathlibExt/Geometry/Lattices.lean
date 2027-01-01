/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Lattices in locally compact and Lie groups -/

@[expose] public section

namespace WantedExt.Geometry.LatticesWanted

open MeasureTheory
open scoped Pointwise

public theorem real_minSmoothness_three_leInfty :
    ENat.LEInfty (minSmoothness ℝ 3) := by
  constructor
  simp

attribute [local instance] real_minSmoothness_three_leInfty

structure LatticePredicates (G : Type*) [Group G] where
  isLattice : Subgroup G → Prop
  isUniform : Subgroup G → Prop
  isNonuniform : Subgroup G → Prop
  isIrreducible : Subgroup G → Prop

/-- **Lattices in locally compact and Lie groups.** Let `G` be a locally compact,
second-countable Hausdorff topological group (for instance, a real Lie group) with its
Borel measurable structure and a left Haar measure `μ`. The lattice predicates are
defined by the following conditions.
A subgroup `Γ` is a lattice exactly when its induced topology is discrete and the
left-coset space `G / Γ`, with its quotient topology and Borel measurable structure,
admits a nonzero finite `G`-invariant regular measure. It is uniform (cocompact) exactly
when it is a lattice and `G / Γ` is compact, and nonuniform exactly when it is a lattice
and `G / Γ` is not compact. If `G` is a finite-dimensional real smooth Lie group with
semisimple Lie algebra, `Γ` is irreducible exactly when it is a lattice, `G` is not
compact, and `Γ N` is dense in `G` for every noncompact closed normal subgroup `N` of
the identity component `G°`. The product uses the inclusion of `G°` into `G`.

Sources: Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015,
Chapter 4, §4.1, Definition 4.1.9 and Definition 4.3.1, https://deductivepress.ca/;
M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972, Chapter I, §1,
https://doi.org/10.1007/978-3-642-86426-1. The invariant measure is required to be
nonzero, as in the standard lattice definition in these sources. -/
public noncomputable def lattices (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    { L : LatticePredicates G //
      (∀ Γ : Subgroup G, L.isLattice Γ ↔
        DiscreteTopology Γ ∧
          letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
          ∃ ν : Measure (G ⧸ Γ), ν ≠ 0 ∧ IsFiniteMeasure ν ∧
            ν.Regular ∧ SMulInvariantMeasure G (G ⧸ Γ) ν) ∧
      (∀ Γ : Subgroup G, L.isUniform Γ ↔ L.isLattice Γ ∧ CompactSpace (G ⧸ Γ)) ∧
      (∀ Γ : Subgroup G, L.isNonuniform Γ ↔ L.isLattice Γ ∧ ¬ CompactSpace (G ⧸ Γ)) ∧
      (∀ (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
        [LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
          ((⊤ : ℕ∞) : WithTop ℕ∞) G]
        [LieAlgebra.IsSemisimple ℝ
          (GroupLieAlgebra (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) G)]
        (Γ : Subgroup G),
        L.isIrreducible Γ ↔ L.isLattice Γ ∧ ¬ CompactSpace G ∧
          ∀ N : Subgroup (Subgroup.connectedComponentOfOne G),
            N.Normal → IsClosed (N : Set (Subgroup.connectedComponentOfOne G)) →
            ¬ IsCompact (N : Set (Subgroup.connectedComponentOfOne G)) →
            Dense ((Γ : Set G) *
              (Subtype.val '' (N : Set (Subgroup.connectedComponentOfOne G))))) } :=
  let isLattice (Γ : Subgroup G) : Prop := DiscreteTopology Γ ∧
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∃ ν : Measure (G ⧸ Γ), ν ≠ 0 ∧ IsFiniteMeasure ν ∧
      ν.Regular ∧ SMulInvariantMeasure G (G ⧸ Γ) ν
  ⟨{ isLattice
     isUniform Γ := isLattice Γ ∧ CompactSpace (G ⧸ Γ)
     isNonuniform Γ := isLattice Γ ∧ ¬ CompactSpace (G ⧸ Γ)
     isIrreducible Γ := isLattice Γ ∧ ¬ CompactSpace G ∧
       ∀ N : Subgroup (Subgroup.connectedComponentOfOne G),
         N.Normal → IsClosed (N : Set (Subgroup.connectedComponentOfOne G)) →
         ¬ IsCompact (N : Set (Subgroup.connectedComponentOfOne G)) →
         Dense ((Γ : Set G) * (Subtype.val '' (N : Set (Subgroup.connectedComponentOfOne G)))) },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

end WantedExt.Geometry.LatticesWanted
