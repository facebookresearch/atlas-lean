/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.FluxCoupling

/-!
# Reversibility classes of reactions

For a metabolic network `(S, Irr)` with steady-state flux cone `fluxCone S Irr`, this module
splits the reactions into the four classes of Larhlimi et al.: fully reversible (`frev`),
pseudo-irreversible with feasible fluxes of both signs (`prev`), the remaining reactions with a
nonzero feasible flux (`irev`), and blocked reactions (`blk`). Each class is the set of reactions
satisfying its defining condition. The four classes are pairwise disjoint, and together they contain
every reaction (`reversibilityClasses_partition`).

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Definition 3,
https://doi.org/10.1186/1471-2105-13-57.
-/

@[expose] public section

namespace WantedExt.Biology.ReversibilityClassesWanted

open WantedExt.Biology.FluxCouplingWanted

/-- The reversible reactions, the complement of the irreversible reactions. -/
def reversibleReactions {n : ℕ} (Irr : Finset (Fin n)) : Set (Fin n) :=
  {i | i ∉ Irr}

/-- A reversible reaction admitting nonzero feasible flux with all irreversible fluxes zero. -/
def IsFullyReversible {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ reversibleReactions Irr ∧
    ∃ v ∈ fluxCone S Irr, v i ≠ 0 ∧ ∀ k ∈ Irr, v k = 0

/-- A reversible reaction that is not fully reversible. -/
def IsPseudoIrreversible {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ reversibleReactions Irr ∧ ¬IsFullyReversible S Irr i

/-- The four reaction classes of the network `(S, Irr)`: `frev`, the fully reversible reactions;
`prev`, the pseudo-irreversible reactions admitting both a positive and a negative feasible flux;
`irev`, the reactions outside `frev ∪ prev` admitting a nonzero feasible flux; and `blk`, the
blocked reactions. -/
structure ReversibilityClasses {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) where
  frev : Set (Fin n)
  prev : Set (Fin n)
  irev : Set (Fin n)
  blk : Set (Fin n)
  mem_frev_iff : ∀ i, i ∈ frev ↔ IsFullyReversible S Irr i
  mem_prev_iff : ∀ i, i ∈ prev ↔
    IsPseudoIrreversible S Irr i ∧
      ∃ vPlus ∈ fluxCone S Irr, ∃ vMinus ∈ fluxCone S Irr,
        0 < vPlus i ∧ vMinus i < 0
  mem_irev_iff : ∀ i, i ∈ irev ↔
    i ∉ frev ∪ prev ∧ ∃ v ∈ fluxCone S Irr, v i ≠ 0
  mem_blk_iff : ∀ i, i ∈ blk ↔ IsBlocked S Irr i

attribute [nolint docBlame] ReversibilityClasses.frev ReversibilityClasses.prev
  ReversibilityClasses.irev ReversibilityClasses.blk

/-- The reversibility classes of the metabolic network `(S, Irr)`, whose steady-state flux cone
is `fluxCone S Irr`. Reversible reactions are the complement of `Irr`. A reversible reaction is
fully reversible when a feasible flux is nonzero there and zero at every irreversible reaction;
otherwise it is pseudo-irreversible. `frev` consists of the fully reversible reactions. `prev`
consists of the pseudo-irreversible reactions admitting both a positive and a negative feasible
flux, possibly in different vectors. `irev` consists of reactions outside `frev ∪ prev` admitting
a nonzero feasible flux. `blk` consists of the blocked reactions.

Source: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Definition 3,
https://doi.org/10.1186/1471-2105-13-57. -/
def reversibilityClasses (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) : ReversibilityClasses S Irr where
  frev := {i | IsFullyReversible S Irr i}
  prev := {i | IsPseudoIrreversible S Irr i ∧
    ∃ vPlus ∈ fluxCone S Irr, ∃ vMinus ∈ fluxCone S Irr, 0 < vPlus i ∧ vMinus i < 0}
  irev := {i | i ∉ {i | IsFullyReversible S Irr i} ∪ {i | IsPseudoIrreversible S Irr i ∧
      ∃ vPlus ∈ fluxCone S Irr, ∃ vMinus ∈ fluxCone S Irr, 0 < vPlus i ∧ vMinus i < 0} ∧
    ∃ v ∈ fluxCone S Irr, v i ≠ 0}
  blk := {i | IsBlocked S Irr i}
  mem_frev_iff _ := Iff.rfl
  mem_prev_iff _ := Iff.rfl
  mem_irev_iff _ := Iff.rfl
  mem_blk_iff _ := Iff.rfl

/-- **The reversibility classes partition the reactions.** For a metabolic network `(S, Irr)` with
`n` reactions and steady-state flux cone `fluxCone S Irr`, the four classes of
`reversibilityClasses` are pairwise disjoint, and their union is the set of all reactions. These
classes are `frev` (fully reversible reactions), `prev` (pseudo-irreversible reactions whose flux
takes both signs on the cone), `irev` (reactions outside `frev ∪ prev` whose flux is not identically
zero on the cone) and `blk` (blocked reactions). No class is claimed to be nonempty.

Source: [A. Larhlimi, L. David, J. Selbig and A. Bockmayr, *F2C2: a fast tool for the computation of
flux coupling in genome-scale metabolic networks* (Definition 3 and the note after
it)][larhlimi2012f2c2]. -/
theorem reversibilityClasses_partition {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (Irr : Finset (Fin n)) :
    let R := reversibilityClasses m n S Irr
    [R.frev, R.prev, R.irev, R.blk].Pairwise Disjoint ∧
      R.blk ∪ R.irev ∪ R.prev ∪ R.frev = Set.univ := by
  intro R
  simp only [List.pairwise_cons, Set.disjoint_left, Set.eq_univ_iff_forall]
  grind [IsPseudoIrreversible, IsFullyReversible, IsBlocked, R.mem_frev_iff, R.mem_prev_iff,
    R.mem_irev_iff, R.mem_blk_iff]

end WantedExt.Biology.ReversibilityClassesWanted
