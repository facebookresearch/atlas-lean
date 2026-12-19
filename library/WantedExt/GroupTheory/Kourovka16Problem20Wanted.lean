/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `KOU-16.20`),
CC BY 4.0.
# Modular non-distributive lattices of dominions in quasivarieties

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 16.20 (A. I. Budkin).
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka16Problem20Wanted

universe u

/-- A quasi-identity: a finite list of word equations implying a word equation (words in countably
many variables). -/
abbrev QId : Type := List (FreeGroup ℕ × FreeGroup ℕ) × (FreeGroup ℕ × FreeGroup ℕ)

/-- `G` satisfies the quasi-identity `q`. -/
def SatQ (G : Type) [Group G] (q : QId) : Prop :=
  ∀ f : ℕ → G, (∀ e ∈ q.1, FreeGroup.lift f e.1 = FreeGroup.lift f e.2) →
    FreeGroup.lift f q.2.1 = FreeGroup.lift f q.2.2

/-- `G` lies in the quasivariety defined by `Q`. -/
def InQV (Q : Set QId) (G : Type) [Group G] : Prop :=
  ∀ q ∈ Q, SatQ G q

/-- The dominion of `H ≤ A` in the quasivariety `Q`: elements on which any two homomorphisms to
groups of `Q` that agree on `H` agree. -/
def dom (Q : Set QId) {A : Type} [Group A] (H : Subgroup A) : Set A :=
  {a | ∀ (B : Type) [Group B], InQV Q B → ∀ f g : A →* B, (∀ h ∈ H, f h = g h) → f a = g a}

/-- The family of dominions `dom^N_A(H)` over the quasivarieties `N ⊆ M` (`M` defined by `Q`). -/
def Dfam (Q : Set QId) (A : Type) [Group A] (H : Subgroup A) : Set (Set A) :=
  {S | ∃ Q' : Set QId, (∀ (B : Type) [Group B], InQV Q' B → InQV Q B) ∧ S = dom Q' H}

/-- There are a quasivariety `M`, a group `A ∈ M` and `H ≤ A` such that the family of dominions of
`H` over the subquasivarieties of `M` is a lattice under inclusion that is modular but not
distributive. -/
def conjecture : Prop :=
  ∃ (Q : Set QId) (A : Type) (_ : Group A) (H : Subgroup A), InQV Q A ∧
    ∃ L : Lattice (Dfam Q A H), (∀ x y : Dfam Q A H, L.le x y ↔ (x : Set A) ⊆ y) ∧
      (∀ x y z : Dfam Q A H, L.le x z → L.sup x (L.inf y z) = L.inf (L.sup x y) z) ∧
      ¬ ∀ x y z : Dfam Q A H, L.sup x (L.inf y z) = L.inf (L.sup x y) (L.sup x z)

-- Carried source audit `KOU-16.20` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes, it can (confirmed by A. I. Budkin), new in v50; target existential. Kourovka
Notebook v50 (2 Nov 2026), Problem 16.20 marked solved: see note; entry status dated 2026-10-20
cites the v48 (6 Oct) revision. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka16Problem20`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka16Problem20Wanted
