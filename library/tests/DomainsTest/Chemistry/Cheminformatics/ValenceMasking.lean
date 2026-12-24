/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Cheminformatics.ValenceMasking

/-!
# Tests for valence masking in sequential graph generation

Compile-time checks for `WantedExt.Chemistry.ValenceMaskingWanted.isAdmissible_iff_all_reachable`:
every state reachable from an admissible seed is admissible, an allowed bond from an admissible
state leads to an admissible state, a neighbour that passes its mask can take a single bond, along
every sequence of states some consecutive pair is not a masked step, and every state reachable from
two unbonded atoms of budget `4` is admissible. Through `labelAllowed_iff` and
`neighborAllowed_iff`, the masks are evaluated on the open state of two unbonded atoms: a triple
bond between them is allowed at budget `4` and rejected at budget `1`, where the neighbour mask
still passes.
-/

public section

open Domains.Chemistry.Cheminformatics.ValenceMolecularGraph
open WantedExt.Chemistry.ValenceMaskingWanted

namespace DomainsTest.Chemistry.Cheminformatics.ValenceMasking

variable {V A : Type*} [Fintype V] [DecidableEq V]

-- Every state reachable from an admissible seed is admissible.
example (ν : A → ℕ) (s t : State V A) (hs : s.molecule.IsAdmissible ν)
    (hst : Relation.ReflTransGen (Step ν) s t) : t.molecule.IsAdmissible ν :=
  (isAdmissible_iff_all_reachable ν s).1.1 hs t hst

-- An allowed bond from an admissible state leads to an admissible state.
example (ν : A → ℕ) (s : State V A) (hs : s.molecule.IsAdmissible ν) {v u : V}
    {k : BondOrder} (hv : v ∉ s.closed) (hne : v ≠ u) (hmask : LabelAllowed ν s v u k) :
    (s.molecule.setBond hne (some k)).IsAdmissible ν :=
  (isAdmissible_iff_all_reachable ν s).1.1 hs _
    (Relation.ReflTransGen.single (Step.add s v u k hv hne hmask))

-- A neighbour that passes its mask can take a single bond.
example (ν : A → ℕ) (s : State V A) {v u : V} (h : NeighborAllowed ν s v u) :
    LabelAllowed ν s v u .single :=
  (isAdmissible_iff_all_reachable ν s).2.1 s v u h

-- No run is infinite: along any sequence of states, some consecutive pair is not a step.
example (ν : A → ℕ) (f : ℕ → State V A) : ∃ n, ¬Step ν (f n) (f (n + 1)) :=
  WellFounded.not_rel_apply_succ (h := (isAdmissible_iff_all_reachable ν (f 0)).2.2) f

-- Two unbonded atoms of one type with budget `4`.
private def atomPair : MolecularGraph (Fin 2) Unit where
  atomType _ := ()
  bondOrder _ := none
  loopless _ := rfl

-- The seed with no closed node is admissible, so every state reachable from it is admissible.
example (t : State (Fin 2) Unit)
    (ht : Relation.ReflTransGen (Step fun _ => 4) ⟨atomPair, ∅⟩ t) :
    t.molecule.IsAdmissible fun _ => 4 :=
  (isAdmissible_iff_all_reachable (fun _ => 4) ⟨atomPair, ∅⟩).1.1 (by decide) t ht

-- At budget `4`, the label mask allows a triple bond between the two open, unbonded atoms.
example : LabelAllowed (fun _ => 4) ⟨atomPair, ∅⟩ 0 1 .triple := by
  rw [labelAllowed_iff, neighborAllowed_iff]
  decide

-- At budget `1`, the neighbour mask still passes for the two open, unbonded atoms.
example : NeighborAllowed (fun _ => 1) ⟨atomPair, ∅⟩ 0 1 := by
  rw [neighborAllowed_iff]
  decide

-- At budget `1`, the label mask rejects a triple bond between them.
example : ¬LabelAllowed (fun _ => 1) ⟨atomPair, ∅⟩ 0 1 .triple := by
  rw [labelAllowed_iff, neighborAllowed_iff]
  decide

end DomainsTest.Chemistry.Cheminformatics.ValenceMasking
