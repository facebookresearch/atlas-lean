/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Mathlib.Order.Cover
public import Mathlib.Order.Partition.Finpartition

/-!
# Separating sets and orientations of Fitch graphs

We represent a rooted phylogenetic tree by its hierarchy `T` on `L`. Inclusion is the
descendant order. Index each edge by its child cluster `w`: cutting this edge separates
exactly the leaves in `w` from those outside. Thus components on leaves are the atoms of
the family of cuts, and a cut contributes an arc from `x` to `y` precisely if `y` is inside
and `x` outside. A block colours the union of the paths from its leaves to its LCA.

## References

* [D. Schaller, M. Hellmuth and P. F. Stadler, *Orientation of Fitch Graphs and
  Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees*
  (arXiv:2112.00403, Definitions 2–5) (not read; unverified)][schaller2023orientation].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FitchOrientation

open RobinsonFouldsLCA (lcaCluster)
open Cslib.Computability.Machines.MECWordRAM

variable {α : Type*} [DecidableEq α] {L : Finset α} (T : Finset (Finset α)) (P : Finpartition L)

def Separates (H : Finset (Finset α)) : Prop :=
  H ⊆ T.erase L ∧ Finpartition.atomise L H = P

def FitchArc (H : Finset (Finset α)) (x y : α) : Prop :=
  ∃ w ∈ H, y ∈ w ∧ x ∉ w

def QuotientArc (A B : Finset α) (H : Finset (Finset α)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, FitchArc H x y

-- Paths include their endpoints, even the path from a singleton leaf to itself.
def HasColor (v A : Finset α) : Prop :=
  A ∈ P.parts ∧ ¬Disjoint v A ∧ v ⊆ lcaCluster L T A

def Colored (v : Finset α) : Prop := ∃ A, HasColor T P v A

-- Three separate equivalences, also used to specify the machine's output codes.
def Classifies (occurs : Finset (Finset α) → Prop) (essential forbidden ambiguous : Prop) : Prop :=
  ((∀ H, Separates T P H → occurs H) ↔ essential) ∧
  ((∀ H, Separates T P H → ¬occurs H) ↔ forbidden) ∧
  (((∃ H, Separates T P H ∧ occurs H) ∧ (∃ H, Separates T P H ∧ ¬occurs H)) ↔ ambiguous)

-- Arbitrarily number the vertices and blocks. The input is a pair of sizes followed by
-- interleaved parent and leaf-label arrays, not the (potentially quadratic) cluster lists.
-- The supremum of the one-based indices returns the unique match, or zero for no match.
noncomputable def inputWord (vertex : Fin T.card ≃ ↥T) (block : Fin P.parts.card ≃ ↥P.parts) :
    ℕ → ℕ
  | 0 => T.card
  | 1 => P.parts.card
  | i + 2 => by
    classical
    exact if h : i / 2 < T.card then
      let v := vertex ⟨i / 2, h⟩
      if i % 2 = 0 then
        Finset.univ.sup fun j => if v ⋖ vertex j then j.val + 1 else 0
      else
        Finset.univ.sup fun j => if v.val.card = 1 ∧ v.val ⊆ (block j).val then j.val + 1 else 0
    else 0

-- Use only a single address argument of the RAM's read-only input port. Both continuations
-- start with the same preprocessed memory; a query must leave it intact for subsequent calls.
def AnswersWithin (c : ℕ) (pre query tabulate : List Instruction) : Prop :=
  ∀ (vertex : Fin T.card ≃ ↥T) (block : Fin P.parts.card ≃ ↥P.parts),
    let k := P.parts.card
    let range := 2 ^ (c * (1 + Nat.log2 L.card))
    let s := run range pre (fun _ i _ => inputWord T P vertex block i) (c * L.card)
    let start := { initial with memory := s.memory }
    let table := (step range tabulate (fun _ _ _ => k))^[c * k ^ 2] start
    s.halted = true ∧ table.halted = true ∧
    ∀ i j : Fin k, i ≠ j →
      let q := (step range query (fun _ a _ => if a = 0 then i.val else j.val))^[c] start
      let out := q.registers 0
      q.halted = true ∧ q.memory = s.memory ∧ table.memory (i.val * k + j.val) = out ∧
        Classifies T P (QuotientArc (block i).val (block j).val) (out = 1) (out = 2) (out = 3)

end Domains.Biology.Phylogenetics.FitchOrientation
