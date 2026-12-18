/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.EquivFin

/-! # General phylogenetic networks with a fixed number of reticulations -/

@[expose] public section

namespace WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- Edge multiplicities on distinctly labelled vertices; binary degrees bound them by two. -/
abbrev NetworkMatrix (n : ℕ) := Fin n → Fin n → Fin 3

/-- Realization by a general rooted binary network with `k` reticulations and the specified
leaf labels. Edges are indexed by `Fin (n + k - 1)`, the edge count of every such network, which
this declaration does not prove. Edge names are auxiliary. -/
def Realizes (k n ℓ : ℕ) (M : NetworkMatrix n) (label : Fin ℓ → Fin n) : Prop :=
  ∃ N : RootedBinaryNetwork (Fin ℓ) (Fin n) (Fin (n + k - 1)),
    N.leaf = label ∧ Nat.card {v // Nat.card {e // N.tgt e = v} = 2} = k ∧
      ∀ u v, Nat.card {e // N.src e = u ∧ N.tgt e = v} = (M u v).val

/-- The number of edge-multiplicity matrices on `n` distinctly labelled vertices that a general
rooted binary network with `k` reticulations realizes and that satisfy `P`. -/
noncomputable def vertexCount (k n : ℕ) (P : NetworkMatrix n → Prop) : ℕ :=
  Nat.card {M : NetworkMatrix n // (∃ ℓ label, Realizes k n ℓ M label) ∧ P M}

/-- Pairs of an edge-multiplicity matrix on `2ℓ + 2k - 1` labelled vertices and an assignment of
the `ℓ` leaf labels to vertices, realized by a general rooted binary network with `k`
reticulations, whose matrix satisfies `P`. Vertices are indexed by `Fin (2 * ℓ + 2 * k - 1)`, the
vertex count of every such network, which this declaration does not prove. -/
abbrev LeafModels (k ℓ : ℕ) (P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop) :=
  {p : NetworkMatrix (2 * ℓ + 2 * k - 1) × (Fin ℓ → Fin (2 * ℓ + 2 * k - 1)) //
    Realizes k (2 * ℓ + 2 * k - 1) ℓ p.1 p.2 ∧ P p.1}

/-- Isomorphism preserves every leaf label and all edge multiplicities. -/
def leafIso {k ℓ : ℕ} {P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop}
    (a b : LeafModels k ℓ P) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2 * ℓ + 2 * k - 1)),
    (∀ u v, b.val.1 (σ u) (σ v) = a.val.1 u v) ∧
      ∀ x, σ (a.val.2 x) = b.val.2 x

/-- The number of general rooted binary networks with `ℓ` labelled leaves and `k` reticulations
satisfying `P`, counted up to renaming of the unlabelled vertices with each leaf label fixed. -/
noncomputable def leafCount (k ℓ : ℕ)
    (P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop) : ℕ :=
  Nat.card (Quot (leafIso (k := k) (ℓ := ℓ) (P := P)))

/-- Every non-leaf vertex has a child of indegree one. -/
def TreeChild {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ∀ v, (∃ w, M v w ≠ 0) →
    ∃ w, M v w ≠ 0 ∧ (∑ u : Fin n, (M u w).val) = 1

/-- Two edges have the same ordered pair of endpoints. -/
def HasParallelEdges {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ∃ u v, (M u v).val = 2

/-- Networks violating the tree-child condition or containing parallel edges. -/
def Exceptional {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ¬ TreeChild M ∨ HasParallelEdges M

/-- `d (1 - (-1)^n) (√2/e)^n n^(n+2k-1)`. -/
noncomputable def vertexScale (k : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  d * (1 - (-1 : ℝ) ^ n) * (Real.sqrt 2 / Real.exp 1) ^ n *
    (n : ℝ) ^ (n + 2 * k - 1)

/-- `2^(3k-1) d (2/e)^ℓ ℓ^(ℓ+2k-1)`. -/
noncomputable def leafScale (k : ℕ) (d : ℝ) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * k - 1) * d * (2 / Real.exp 1) ^ ℓ *
    (ℓ : ℝ) ^ (ℓ + 2 * k - 1)

/-- For each fixed `k ≥ 1`, the general vertex-labelled and leaf-labelled binary rooted
phylogenetic network counts have the stated asymptotics with shared positive constants `d k`,
where `d 1 = sqrt 2 / 4`, `d 2 = sqrt 2 / 32` and `d 3 = sqrt 2 / 384`.
General networks impose no tree-child or simplicity restriction. Both counts have the same
leading terms, including their exponential and polynomial orders, as tree-child networks;
networks failing tree-child or having parallel edges are negligible on these scales.
The vertex-labelled parity factor is retained on all natural sizes using `IsEquivalent`,
rather than dividing by a term that vanishes at even sizes.

Sources: M. Mansouri, "Counting general phylogenetic networks", Australasian Journal of
Combinatorics 83 (2022), 40–86, https://ajc.maths.uq.edu.au/v83.p040;
arXiv:2005.14547 (2020), Section 1, Theorems 1–2 and the skeleton-decomposition and
singularity-analysis sections, https://doi.org/10.48550/arXiv.2005.14547. -/
public theorem_wanted generalNetworkCount_isEquivalent :
    ∃ d : ℕ → ℝ,
      d 1 = Real.sqrt 2 / 4 ∧ d 2 = Real.sqrt 2 / 32 ∧ d 3 = Real.sqrt 2 / 384 ∧
      ∀ k : ℕ, 1 ≤ k →
        0 < d k ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (vertexCount k n (fun _ => True) : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ (fun _ => True) : ℝ)) (leafScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (vertexCount k n TreeChild : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ TreeChild : ℝ)) (leafScale k (d k)) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun n : ℕ => (vertexCount k n Exceptional : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ Exceptional : ℝ)) (leafScale k (d k))

end WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted
