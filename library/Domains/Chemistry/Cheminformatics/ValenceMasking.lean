/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
public import Mathlib.Logic.Relation

/-!
# Valence masking in sequential graph generation

A sequential generator grows a typed molecular graph on a fixed finite set of nodes. At each step
an open node either adds a single, double or triple bond to a node that passes the neighbour mask,
with an order that passes the corrected label mask, or stops and is closed for good. This module
defines the states, the two masks and the step relation. It proves that every state reachable
from a seed is admissible exactly when the seed is, that a neighbour passing its mask always admits
a single bond, and that no run is infinite.

## Main definitions

* `WantedExt.Chemistry.ValenceMaskingWanted.State`: a partial molecular graph with its closed
  nodes.
* `WantedExt.Chemistry.ValenceMaskingWanted.NeighborAllowed` and
  `WantedExt.Chemistry.ValenceMaskingWanted.LabelAllowed`: the neighbour mask and the corrected
  label mask, unfolded for importers by `neighborAllowed_iff` and `labelAllowed_iff`.
* `WantedExt.Chemistry.ValenceMaskingWanted.Step`: one masked generation step.

## Main results

* `WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable`: the three properties
  above.

## References

* [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
  Autoencoders for Molecule Design* (§§3 and 5.2) (not read; unverified)][liu2019constrained]
-/

public section

namespace WantedExt.Chemistry.ValenceMaskingWanted

open Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

/-- A partial molecular graph together with the nodes closed to further edge attachments. -/
structure State (V A : Type*) [Fintype V] [DecidableEq V] where
  /-- The current typed molecular graph. -/
  molecule : MolecularGraph V A
  /-- Nodes that have been stopped and cannot be reopened. -/
  closed : Finset V

/-- The printed neighbour mask is nonzero: both endpoints have unspent budget, the pair is
nonadjacent and distinct, and the target is not closed. -/
def NeighborAllowed {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) : Prop :=
  s.molecule.explicitDegree v < ν (s.molecule.atomType v) ∧
    s.molecule.explicitDegree u < ν (s.molecule.atomType u) ∧
    ¬s.molecule.graph.Adj v u ∧ v ≠ u ∧ u ∉ s.closed

/-- The corrected label mask is nonzero: the neighbour passes its mask and the bond order `ℓ`
fits the residual budgets at both endpoints, `ℓ ≤ min(bᵥ* − bᵥ, bᵤ* − bᵤ)`. This corrects the
label mask printed in Liu et al., §5.2, immediately after (3), whose target-only test
`bᵤ* − bᵤ ≤ ℓ` permits order three when one unit of valence is left at both otherwise eligible
endpoints. -/
def LabelAllowed {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) (k : BondOrder) : Prop :=
  NeighborAllowed ν s v u ∧
    k.val ≤ min (s.molecule.implicitValence ν v) (s.molecule.implicitValence ν u)

-- The neighbour mask in terms of the graph, for importers that do not see its body.
theorem neighborAllowed_iff {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) :
    NeighborAllowed ν s v u ↔
      s.molecule.explicitDegree v < ν (s.molecule.atomType v) ∧
        s.molecule.explicitDegree u < ν (s.molecule.atomType u) ∧
        ¬s.molecule.graph.Adj v u ∧ v ≠ u ∧ u ∉ s.closed :=
  Iff.rfl

-- The corrected label mask in terms of the neighbour mask and the residual budgets.
theorem labelAllowed_iff {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ)
    (s : State V A) (v u : V) (k : BondOrder) :
    LabelAllowed ν s v u k ↔
      NeighborAllowed ν s v u ∧
        k.val ≤ min (s.molecule.implicitValence ν v) (s.molecule.implicitValence ν u) :=
  Iff.rfl

/-- The support of a masked generation step. An open current node either adds an allowed bond
or takes the unmasked stop option, closing itself without changing the graph. -/
inductive Step {V A : Type*} [Fintype V] [DecidableEq V] (ν : A → ℕ) :
    State V A → State V A → Prop where
  /-- Draw an allowed bond, preserving the set of closed nodes. -/
  | add (s : State V A) (v u : V) (k : BondOrder) (hv : v ∉ s.closed) (hne : v ≠ u)
      (hmask : LabelAllowed ν s v u k) :
      Step ν s ⟨s.molecule.setBond hne (some k), s.closed⟩
  /-- Stop processing an open node and close it permanently. -/
  | stop (s : State V A) (v : V) (hv : v ∉ s.closed) :
      Step ν s ⟨s.molecule, insert v s.closed⟩

/-- **Valence masking in sequential graph generation.** On a fixed finite set of typed nodes,
initial admissibility is equivalent to admissibility of every state reachable by the corrected
mask, including the zero-step state. Each new single, double, or triple bond must fit both
endpoint residual budgets simultaneously; equivalently, each updated explicit degree is within
its atom-type budget. This applies to any admissible seed, including a typed node set with no
edges. Initial admissibility is necessary because stopping or returning at step zero cannot
repair an inadmissible seed.

Every neighbour passing its mask admits a single bond under the corrected label mask.

The reversed step relation is well founded, so no infinite run exists. Each addition occupies
a previously absent pair, and each stop permanently closes an open node; both resources are
finite. Liu et al., §5.2, fill the remaining valence with single-bonded hydrogens after
termination; `MolecularGraph.saturate_explicitDegree` is that saturation step.

The two-sided order bound is an original correction to the printed label mask, whose target
residual inequality has the opposite direction and does not constrain the source residual.
The relation records allowed choices, independent of their separately normalized sampling
weights, and forgets the processing queue.

Source: Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design*, Advances in Neural Information
Processing Systems 31 (2018), §§3 and 5.2, https://arxiv.org/abs/1805.09076v2. -/
theorem isAdmissible_iff_all_reachable {V A : Type*} [Fintype V] [DecidableEq V]
    (ν : A → ℕ) (initial : State V A) :
    (initial.molecule.IsAdmissible ν ↔
      ∀ final : State V A, Relation.ReflTransGen (Step ν) initial final →
        final.molecule.IsAdmissible ν) ∧
      (∀ (s : State V A) (v u : V),
        NeighborAllowed ν s v u → LabelAllowed ν s v u BondOrder.single) ∧
      WellFounded (fun (b a : State V A) => Step ν a b) := by
  -- One step preserves admissibility, by `MolecularGraph.isAdmissible_addBond_iff`.
  have hstep : ∀ s t : State V A, Step ν s t → s.molecule.IsAdmissible ν →
      t.molecule.IsAdmissible ν := by
    intro s t h hs
    cases h with
    | add v u k hv hne hmask =>
      obtain ⟨⟨-, -, hadj, -, -⟩, hk⟩ := hmask
      exact (s.molecule.isAdmissible_addBond_iff hs hne hadj k).2 (le_min_iff.1 hk)
    | stop v hv => exact hs
  refine ⟨⟨fun h final hreach => ?_, fun h => h initial Relation.ReflTransGen.refl⟩, ?_, ?_⟩
  · induction hreach with
    | refl => exact h
    | tail _ hst ih => exact hstep _ _ hst ih
  · intro s v u hN
    refine ⟨hN, ?_⟩
    obtain ⟨hv, hu, -, -, -⟩ := hN
    rw [show BondOrder.single.val = 1 from rfl, le_min_iff]
    simp only [MolecularGraph.implicitValence]
    omega
  · -- Runs end because each step lowers the number of absent pairs plus open nodes: each
    -- addition fills an absent pair and each stop closes an open node.
    let f : State V A → ℕ := fun s =>
      (Finset.univ.filter (fun e : Sym2 V => ¬e.IsDiag ∧ s.molecule.bondOrder e = none)).card +
        (Finset.univ \ s.closed).card
    refine Subrelation.wf (r := InvImage (· < ·) f) (fun {b a} h => ?_)
      (InvImage.wf f wellFounded_lt)
    change f b < f a
    cases h with
    | add v u k hv hne hmask =>
      obtain ⟨⟨-, -, hadj, -, -⟩, -⟩ := hmask
      have hnone : a.molecule.bondOrder s(v, u) = none :=
        Option.not_isSome_iff_eq_none.1 hadj
      have hlt : (Finset.univ.filter (fun e : Sym2 V =>
            ¬e.IsDiag ∧ (a.molecule.setBond hne (some k)).bondOrder e = none)).card <
          (Finset.univ.filter (fun e : Sym2 V =>
            ¬e.IsDiag ∧ a.molecule.bondOrder e = none)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s(v, u), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [Sym2.mk_isDiag_iff]; exact hne, hnone⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro _
            simp [MolecularGraph.setBond]
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          obtain ⟨hd, he⟩ := he
          refine ⟨hd, ?_⟩
          by_cases hev : e = s(v, u)
          · simp [MolecularGraph.setBond, hev] at he
          · simpa [MolecularGraph.setBond, hev] using he
      simp only [f]
      omega
    | stop v hv =>
      have hlt : (Finset.univ \ insert v a.closed).card < (Finset.univ \ a.closed).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _))]
        exact ⟨v, by simp [hv], by simp⟩
      simp only [f]
      omega

end WantedExt.Chemistry.ValenceMaskingWanted
