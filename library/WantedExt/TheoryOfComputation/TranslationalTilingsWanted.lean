/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.PeriodicTilingConjectureWanted
public import MathlibExt.Combinatorics.Enumerative.LunnonDimensionDecomposition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace Cslib.TranslationalTilingsWanted

open scoped Pointwise
open MetaMathlibExt
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- An occurrence records the tile type, translation vector, and cell in that tile. -/
def TranslationOccurrence {G : Type*} {J : ℕ} (F : Fin J → Finset G)
    (A : Fin J → Set G) : Type _ :=
  Σ j : Fin J, A j × ↥(F j)

def translationSum {G : Type*} [AddCommGroup G] {J : ℕ}
    (F : Fin J → Finset G) (A : Fin J → Set G) (t : TranslationOccurrence F A) : G :=
  t.2.1.val + t.2.2.val

/-- The cyclic factors are encoded by their moduli; valid moduli are positive. -/
abbrev CyclicProduct (moduli : List ℕ) :=
  (i : Fin moduli.length) → ZMod (moduli.get i)

/-- Coordinates, tile lists, a lattice basis, and coset representatives are finite data. -/
structure GroupTilingInput where
  dimension : ℕ
  moduli : List ℕ
  tiles : List (List ((Fin dimension → ℤ) × CyclicProduct moduli))
  latticeBasis : Fin dimension → Fin dimension → ℤ
  representatives : List ((Fin dimension → ℤ) × CyclicProduct moduli)

def inputLattice (I : GroupTilingInput) : AddSubgroup (Fin I.dimension → ℤ) :=
  AddSubgroup.closure (Set.range I.latticeBasis)

def groupInputValid (I : GroupTilingInput) : Prop :=
  (∀ n ∈ I.moduli, 0 < n) ∧ LinearIndependent ℤ I.latticeBasis ∧ (inputLattice I).FiniteIndex

def groupTiles (I : GroupTilingInput) (j : Fin I.tiles.length) :
    Finset ((Fin I.dimension → ℤ) × CyclicProduct I.moduli) :=
  (I.tiles.get j).toFinset

/-- The region is a finite union of cosets of the encoded lattice times the trivial subgroup. -/
def groupRegion (I : GroupTilingInput) :
    Set ((Fin I.dimension → ℤ) × CyclicProduct I.moduli) :=
  {x | ∃ r ∈ I.representatives, ∃ z ∈ inputLattice I, x = r + (z, 0)}

/-- A cell is realized as its closed unit square, so neighboring cells share their boundary. -/
def polyominoShape (p : Finset (latticeCell 2)) : Set (Fin 2 → ℝ) :=
  ⋃ c ∈ p, Set.pi Set.univ (fun i => Set.Icc (c i : ℝ) ((c i : ℝ) + 1))

def polyominoTiles (input : List (List (latticeCell 2))) : Finset (Finset (latticeCell 2)) :=
  letI : DecidableEq (latticeCell 2) := inferInstanceAs (DecidableEq (Fin 2 → ℤ))
  (input.map List.toFinset).toFinset

/-- For an additive abelian group G, this record specifies unique representation by translated tile
cells (equivalently a disjoint cover), its one-tile case, and periodicity by finite-index
invariance. Planar tilings cover the plane by translates of nonempty edge-connected polyominoes with
disjoint interiors. A valid group input has a periodic region and is accepted exactly when its tiles
tile that region; a planar input is accepted exactly when its distinct decoded tiles number k and
tile the plane. -/
structure TranslationalTilingDefinitions (G : Type*) [AddCommGroup G] where
  groupTiling : {J : ℕ} → (Fin J → Finset G) → (Fin J → Set G) → Set G → Prop
  groupTiling_spec : ∀ {J : ℕ} (F : Fin J → Finset G) (A : Fin J → Set G) (E : Set G),
    groupTiling F A E ↔
      Set.range (translationSum F A) = E ∧ Function.Injective (translationSum F A)
  groupTiling_disjointUnion :
    ∀ {J : ℕ} (F : Fin J → Finset G) (A : Fin J → Set G) (E : Set G),
      groupTiling F A E ↔
        (⋃ j, ⋃ a ∈ A j, a +ᵥ (↑(F j) : Set G)) = E ∧
        Set.PairwiseDisjoint {t : Fin J × G | t.2 ∈ A t.1}
          (fun t => t.2 +ᵥ (↑(F t.1) : Set G))
  monotiling : Set G → Finset G → Set G → Prop
  monotiling_spec : ∀ (A : Set G) (F : Finset G) (E : Set G),
    monotiling A F E ↔ groupTiling (J := 1) (fun _ => F) (fun _ => A) E
  periodicity_spec : ∀ E : Set G,
    IsPeriodicTilingSet E ↔
      ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∀ h ∈ H, h +ᵥ E = E
  planeTiling : Finset (Finset (latticeCell 2)) → Prop
  planeTiling_spec : ∀ P : Finset (Finset (latticeCell 2)),
    planeTiling P ↔
      (∀ p ∈ P, isPolycubeCells 2 p) ∧
      ∃ A : Finset (latticeCell 2) → Set (Fin 2 → ℝ),
        (⋃ p ∈ P, ⋃ v ∈ A p, v +ᵥ polyominoShape p) = Set.univ ∧
        Set.PairwiseDisjoint
          {t : Finset (latticeCell 2) × (Fin 2 → ℝ) | t.1 ∈ P ∧ t.2 ∈ A t.1}
          (fun t => interior (t.2 +ᵥ polyominoShape t.1))
  groupProblem : GroupTilingInput → Prop
  groupProblem_spec : ∀ I : GroupTilingInput,
    groupProblem I ↔ groupInputValid I ∧
      ∃ A : Fin I.tiles.length → Set ((Fin I.dimension → ℤ) × CyclicProduct I.moduli),
        Set.range (translationSum (groupTiles I) A) = groupRegion I ∧
          Function.Injective (translationSum (groupTiles I) A)
  groupRegion_periodic : ∀ I : GroupTilingInput,
    groupInputValid I → IsPeriodicTilingSet (groupRegion I)
  polyominoProblem : ℕ → List (List (latticeCell 2)) → Prop
  polyominoProblem_spec : ∀ (k : ℕ) (input : List (List (latticeCell 2))),
    polyominoProblem k input ↔
      (polyominoTiles input).card = k ∧ planeTiling (polyominoTiles input)

/-- **Translational tilings by finitely many tiles.** Supply the group and planar tiling
predicates with their defining specifications, including the corresponding finite-input
existence problems. Group tilings require exactly one triple `(j, a, f)` over every point
of the region and no sums outside it, equivalently a disjoint union of translates.
The one-tile specialization is the relation written `A ⊕ F = E`. Strong periodicity uses
the existing finite-index, finite-union-of-cosets predicate.

The finite encoding uses a list of positive cyclic moduli, coordinates, lists of elements,
and an independent lattice basis of finite index with coset representatives. Taking no
cyclic factors gives the stated encoding `E = R + Λ` in `ℤᵈ`; allowing coordinates in the
cyclic factors also encodes periodic regions in `ℤᵈ × G₀`. Planar tiles reuse the existing
nonempty, edge-connected polycube predicate in dimension two and are realized as unions of
their cells' closed unit squares. Translation vectors are arbitrary real vectors; interiors,
rather than boundaries, must be disjoint. The fixed-`k` problem counts the set of decoded tiles.
These are existence problems; no decidability or undecidability assertion is made.

Sources: Greenfeld–Tao, "Undecidability of translational monotilings", arXiv:2309.09504v2,
§1.1, https://doi.org/10.4171/JEMS/1673; Greenfeld–Tao, "Undecidable translational tilings
with only two tiles, or one nonabelian tile", arXiv:2108.07902v1, §1.4, equation (1.3),
https://doi.org/10.1007/s00454-022-00426-4; Yang–Zhang, "Translational tiling with 8
polyominoes is undecidable", arXiv:2403.13472v1, §1, Problem 1,
https://doi.org/10.1007/s00454-024-00706-1. -/
public def_wanted translational_tiling_definitions (G : Type*) [AddCommGroup G] :
  TranslationalTilingDefinitions G

end Cslib.TranslationalTilingsWanted
