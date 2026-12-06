/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Data.Multiset.Count

@[expose] public section

namespace WantedExt.Biology.PersistentHomologyBarcodesWanted

open scoped ENNReal

/-- Rips faces for an extended-valued dissimilarity. Negative scales give the empty complex. -/
def ripsComplex {X : Type*} (d : X → X → ℝ≥0∞) (r : ℝ) :
    PreAbstractSimplicialComplex X where
  faces := {s | 0 ≤ r ∧ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, d a b ≤ ENNReal.ofReal r}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.2.1, fun _ hts ht =>
      ⟨hs.1, ht, fun a ha b hb => hs.2.2 a (hts ha) b (hts hb)⟩⟩

theorem ripsComplex_mono {X : Type*} (d : X → X → ℝ≥0∞) :
    Monotone (ripsComplex d) := by
  intro r r' h s hs
  exact ⟨hs.1.trans h, hs.2.1,
    fun a ha b hb => (hs.2.2 a ha b hb).trans (ENNReal.ofReal_le_ofReal h)⟩

theorem ripsComplex_eq_bot_of_neg {X : Type*} (d : X → X → ℝ≥0∞)
    (r : ℝ) (hr : r < 0) : ripsComplex d r = ⊥ := by
  apply le_antisymm
  · intro s hs
    exact (not_le_of_gt hr hs.1).elim
  · exact bot_le

/-- Restrict a complex to atoms in a selected set, retaining the ambient vertex type. -/
def restrictComplex {X : Type*} (K : PreAbstractSimplicialComplex X) (A : Set X) :
    PreAbstractSimplicialComplex X where
  faces := {s | s ∈ K ∧ ↑s ⊆ A}
  isRelLowerSet_faces := fun _ hs =>
    ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
      ⟨(K.isRelLowerSet_faces hs.1).2 hts ht,
        fun _ ha => hs.2 (hts ha)⟩⟩

/-- All degrees and filtration stages embed into this common space of simplex coefficients. -/
abbrev AmbientChains (X : Type*) := Finset X →₀ ZMod 2

/-- Ordinary degree-`k` chains: coefficients supported on faces with `k + 1` vertices. -/
def chains {X : Type*} (K : PreAbstractSimplicialComplex X) (k : ℕ) :
    Submodule (ZMod 2) (AmbientChains X) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {s | s ∈ K ∧ s.card = k + 1}

/-- The ordinary simplicial boundary over `ZMod 2`; vertex boundaries are zero. -/
noncomputable def boundary (X : Type*) [DecidableEq X] :
    AmbientChains X →ₗ[ZMod 2] AmbientChains X :=
  Finsupp.linearCombination (ZMod 2) fun s =>
    if 1 < s.card then ∑ a ∈ s, Finsupp.single (s.erase a) 1 else 0

/-- Kernel of the boundary restricted to the degree-`k` chain group, in the common space. -/
noncomputable def cycles {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X) (k : ℕ) :
    Submodule (ZMod 2) (AmbientChains X) :=
  chains K k ⊓ LinearMap.ker (boundary X)

/-- Image of the boundary on degree-`k + 1` chains, in the common space. -/
noncomputable def boundaries {X : Type*} [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (k : ℕ) :
    Submodule (ZMod 2) (AmbientChains X) :=
  (chains K (k + 1)).map (boundary X)

/-- `Z_k(K) / (B_k(L) ∩ Z_k(K))`; `comap` makes the denominator a submodule of `Z_k(K)`.
For `K ≤ L` this is the image of the induced map on ordinary homology. -/
abbrev persistentHomology {X : Type*} [DecidableEq X]
    (K L : PreAbstractSimplicialComplex X) (k : ℕ) :=
  let Z := cycles K k
  letI : AddCommGroup Z := Z.addCommGroup
  letI : Module (ZMod 2) Z := Z.module
  Z ⧸ ((boundaries L k ⊓ Z).comap Z.subtype)

/-- A birth stage and an optional death stage; `none` means survival beyond the final stage. -/
abbrev Bar (m : ℕ) := Fin (m + 1) × Option (Fin (m + 1))

/-- Finite bars are half-open intervals; surviving bars have no finite upper endpoint. -/
def barInterval {m : ℕ} (x : Fin (m + 1) → ℝ) (b : Bar m) : Set ℝ :=
  match b.2 with
  | some j => Set.Ico (x b.1) (x j)
  | none => Set.Ici (x b.1)

/-- Count, with multiplicity, bars containing both stages of a persistence query. -/
noncomputable def barCount {m : ℕ} (x : Fin (m + 1) → ℝ)
    (barcode : Multiset (Bar m)) (i j : Fin (m + 1)) : ℕ := by
  classical
  exact barcode.countP fun b => x i ∈ barInterval x b ∧ x j ∈ barInterval x b

/-- **Persistent homology barcodes of finite Vietoris–Rips filtrations.**
A finite atom type has a symmetric dissimilarity in `ℝ≥0∞` with zero diagonal, without a
triangle-inequality assumption. Rips faces are the nonempty subsets with all pairwise
values at most the nonnegative scale, and the complexes increase with scale.

For a finite filtration starting empty, ordinary simplicial chains over `ZMod 2` have
square-zero boundary, cycles are kernels and boundaries are images contained in cycles.
There is a multiset of birth/death intervals in each degree whose count across stages
`i ≤ j` is the dimension of `Z_k(K_i) / (B_k(K_j) ∩ Z_k(K_i))`. In particular, putting
`j = i + p` gives persistent homology whenever `i + p ≤ m`, and putting `j = i` gives the
Betti number, the cycle dimension minus the boundary dimension.

The construction applies separately to every atom subset `A`; taking
`A = {a | element a ∈ selectedTypes}` gives element-specific persistence, including carbon
and nitrogen/oxygen selections. Restricted filtrations may have repeated complexes.
Strictly increasing real stage labels distinguish births and deaths. For the Rips instance,
use `K i = ripsComplex d (x i)` and label the initial empty stage below zero. Surviving
classes are represented by bars with no death stage, rather than an invented finite death.

Source: Z. Cang, L. Mu and G.-W. Wei, "Representability of algebraic topology for biomolecules
in machine learning based scoring and virtual screening", PLoS Computational Biology
14:e1005929 (2018), Methods, "Persistent homology", "Element specific persistent homology"
and "Distance matrix induced persistent homology", equations (3)–(10),
https://doi.org/10.1371/journal.pcbi.1005929. -/
public theorem_wanted persistentHomologyBarcodes (X : Type*) [Fintype X] [DecidableEq X]
    (d : X → X → ℝ≥0∞) (hd_symm : ∀ a b, d a b = d b a)
    (hd_diag : ∀ a, d a a = 0) (m : ℕ)
    (K : Fin (m + 1) → PreAbstractSimplicialComplex X) (hK_zero : K 0 = ⊥)
    (hK_mono : Monotone K) (x : Fin (m + 1) → ℝ) (hx : StrictMono x) :
    (boundary X).comp (boundary X) = 0 ∧
    (∀ (A : Set X) (k : ℕ) (i : Fin (m + 1)),
      boundaries (restrictComplex (K i) A) k ≤ chains (restrictComplex (K i) A) k ∧
      boundaries (restrictComplex (K i) A) k ≤ cycles (restrictComplex (K i) A) k) ∧
    ∃ barcode : Set X → ℕ → Multiset (Bar m),
      ∀ (A : Set X) (k : ℕ),
        (∀ b ∈ barcode A k, b.1 ≠ 0 ∧ ∀ j, b.2 = some j → b.1 < j) ∧
        (∀ i j : Fin (m + 1), i ≤ j →
          Module.finrank (ZMod 2)
              (persistentHomology (restrictComplex (K i) A) (restrictComplex (K j) A) k) =
            barCount x (barcode A k) i j) ∧
        (∀ i : Fin (m + 1),
          Module.finrank (ZMod 2)
              (persistentHomology (restrictComplex (K i) A) (restrictComplex (K i) A) k) =
            Module.finrank (ZMod 2) (cycles (restrictComplex (K i) A) k) -
              Module.finrank (ZMod 2) (boundaries (restrictComplex (K i) A) k) ∧
          Module.finrank (ZMod 2) (cycles (restrictComplex (K i) A) k) -
              Module.finrank (ZMod 2) (boundaries (restrictComplex (K i) A) k) =
            barCount x (barcode A k) i i)

end WantedExt.Biology.PersistentHomologyBarcodesWanted
