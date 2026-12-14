/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators

/-!
# Stereoisomers of open-chain aldoses

An open-chain aldose with `n` carbons carries its aldehyde group on carbon 1 and a `CH₂OH`
group on carbon `n`; carbons `2, …, n - 1` are its chirality centres. A stereoisomer assigns a
configuration, `R` or `S`, to every chirality centre. A *D sugar* has configuration `R` at
the chirality centre farthest from the carbonyl group, carbon `n - 1`, as D-glyceraldehyde
does; the enantiomer of a stereoisomer has the opposite configuration at every centre, and the
enantiomer of a D sugar is the corresponding *L sugar*. Only open-chain forms are counted:
the anomers produced by ring closure and the ketoses are outside this model.

## Main results

* `card_stereoisomer`: there are `2 ^ (n - 2)` assignments of configurations to the `n - 2`
  centres, the stereoisomers of an open-chain aldose with `n ≥ 3` carbons.
* `isD_enantiomer_iff`: the enantiomer of a stereoisomer is a D sugar exactly when the
  stereoisomer is not.
* `aldose_stereoisomer_table`: for three to six carbons, the numbers of chirality centres,
  stereoisomers and D,L pairs of enantiomers are `1, 2, 1`, `2, 4, 2`, `3, 8, 4` and
  `4, 16, 8`.

## References

* J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3–25.4 (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.AldoseStereoisomers

/-- The configuration of a chirality centre in the Cahn–Ingold–Prelog convention, `R` or `S`.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3 (not read; unverified). -/
inductive Configuration
  | R
  | S
  deriving DecidableEq, Repr

instance : Fintype Configuration where
  elems := {.R, .S}
  complete x := by cases x <;> simp

/-- The opposite configuration: `R` and `S` are exchanged. A mirror image has the opposite
configuration at every chirality centre.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3 (not read; unverified). -/
def Configuration.opposite : Configuration → Configuration
  | .R => .S
  | .S => .R

/-- The chirality centres of an open-chain aldose with `n ≥ 3` carbons, carbons `2, …, n - 1`.
The indexing by `Fin (n - 2)` is a choice made here: index `i` stands for carbon `i + 2`, so
the last index, `n - 3`, is the centre farthest from the carbonyl group. For `n < 3` there is
no chirality centre and no last index; this is the empty-index convention of `n - 2 = 0`, not a
chemical claim.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.4 (not read; unverified). -/
abbrev ChiralityCentre (n : ℕ) : Type := Fin (n - 2)

/-- A stereoisomer of the open-chain aldose with `n` carbons: a configuration at each of its
chirality centres.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.4 (not read; unverified). -/
abbrev Stereoisomer (n : ℕ) : Type := ChiralityCentre n → Configuration

variable {n : ℕ}

/-- The enantiomer of a stereoisomer: the opposite configuration at every chirality centre.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3 (not read; unverified). -/
def enantiomer (s : Stereoisomer n) : Stereoisomer n := fun i => (s i).opposite

/-- A stereoisomer of an aldose with at least three carbons is a *D sugar* when the chirality
centre farthest from the carbonyl group, carbon `n - 1`, has configuration `R`, as in
D-glyceraldehyde. It is an *L sugar* otherwise.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3 (not read; unverified). -/
def IsD (h : 3 ≤ n) (s : Stereoisomer n) : Prop := s ⟨n - 3, by omega⟩ = .R

instance (h : 3 ≤ n) : DecidablePred (IsD h) := fun s =>
  inferInstanceAs (Decidable (s ⟨n - 3, by omega⟩ = .R))

/-- The D,L pairs of enantiomers: the sets `{s, enantiomer s}` over all stereoisomers `s`. The
encoding of a pair as a two-element finite set is a choice made here. For `n ≥ 3` each such set
consists of two distinct enantiomers, one D sugar and one L sugar. For `n < 3` the only
assignment is the empty one, which its enantiomer fixes, so `dlPairs n` is then one singleton
rather than a pair of distinct enantiomers.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.4 (not read; unverified). -/
def dlPairs (n : ℕ) : Finset (Finset (Stereoisomer n)) :=
  Finset.univ.image fun s => {s, enantiomer s}

-- There are `2 ^ (n - 2)` assignments of configurations to `n - 2` centres; for `n ≥ 3` these
-- are the stereoisomers of the open-chain aldose with `n` carbons.
theorem card_stereoisomer (n : ℕ) : Fintype.card (Stereoisomer n) = 2 ^ (n - 2) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl

-- Taking the enantiomer twice returns the stereoisomer.
@[simp] theorem enantiomer_enantiomer (s : Stereoisomer n) : enantiomer (enantiomer s) = s := by
  funext i
  unfold enantiomer
  cases s i <;> rfl

-- The enantiomer of a stereoisomer is a D sugar exactly when the stereoisomer is an L sugar.
theorem isD_enantiomer_iff (h : 3 ≤ n) (s : Stereoisomer n) :
    IsD h (enantiomer s) ↔ ¬ IsD h s := by
  unfold IsD enantiomer
  cases s ⟨n - 3, by omega⟩ <;> simp [Configuration.opposite]

/-- **Number of stereoisomers of an aldose.** For open-chain aldoses with three to six
carbons, the aldotrioses (glyceraldehyde), aldotetroses, aldopentoses and aldohexoses, the
numbers of chirality centres, stereoisomers and D,L pairs of enantiomers are `1, 2, 1`,
`2, 2 ^ 2 = 4, 2`, `3, 2 ^ 3 = 8, 4` and `4, 2 ^ 4 = 16, 8`; in each case the D sugars are
half of the stereoisomers.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3 for glyceraldehyde, §25.4 for the
others (not read; unverified). -/
theorem aldose_stereoisomer_table :
    (Fintype.card (ChiralityCentre 3) = 1 ∧ Fintype.card (Stereoisomer 3) = 2 ∧
      (dlPairs 3).card = 1 ∧ (Finset.univ.filter (IsD (n := 3) (by omega))).card = 1) ∧
    (Fintype.card (ChiralityCentre 4) = 2 ∧ Fintype.card (Stereoisomer 4) = 2 ^ 2 ∧
      (dlPairs 4).card = 2 ∧ (Finset.univ.filter (IsD (n := 4) (by omega))).card = 2) ∧
    (Fintype.card (ChiralityCentre 5) = 3 ∧ Fintype.card (Stereoisomer 5) = 2 ^ 3 ∧
      (dlPairs 5).card = 4 ∧ (Finset.univ.filter (IsD (n := 5) (by omega))).card = 4) ∧
    (Fintype.card (ChiralityCentre 6) = 4 ∧ Fintype.card (Stereoisomer 6) = 2 ^ 4 ∧
      (dlPairs 6).card = 8 ∧ (Finset.univ.filter (IsD (n := 6) (by omega))).card = 8) := by
  refine ⟨⟨by simp, card_stereoisomer 3, by decide, by decide⟩,
    ⟨by simp, card_stereoisomer 4, by decide, by decide⟩,
    ⟨by simp, card_stereoisomer 5, by decide, by decide⟩,
    ⟨by simp, card_stereoisomer 6, by decide, by decide⟩⟩

end Domains.Biology.Biochemistry.AldoseStereoisomers
