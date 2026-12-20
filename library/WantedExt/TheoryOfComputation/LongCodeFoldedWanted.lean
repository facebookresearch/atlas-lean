/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Analysis.Fourier.BooleanCube

@[expose] public section

set_option autoImplicit false

namespace Cslib.LongCodeFoldedWanted

open BooleanCube
open scoped BigOperators

/-!
# Long code and folded tables

For a finite label set `α` with `|α| = n` (here `Fin n`), the long code of `a ∈ α`
is the dictator table `LC(a)(g) = g(a)` on the `n`-dimensional cube. A table is
folded (odd) when it commutes with complementation.
-/

/-- **A folded table commutes with Boolean complementation.**
A table `B : {0,1}^n → {0,1}` is folded when
`B(ḡ) = !(B g)` for every `g`, where `ḡ = fun i => !(g i)` is the complement
(tablewise Boolean negation) and `! ` is Boolean negation.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4), 2001.

Source: R. O'Donnell, "Analysis of Boolean Functions", Cambridge University Press, 2014. -/
def IsFolded (n : ℕ) (B : BoolCube n → Bool) : Prop :=
  ∀ g : BoolCube n, B (fun i : Fin n => !(g i)) = !(B g)

/-- **A long-code specification pairs coordinate tables with their folding and distance laws.**
A bundle, for `n` labels, of the
long-code function and the folded predicate over tables on the `n`-dimensional cube,
together with their basic properties. `longCode a` is the dictator table indexed by `a`
(`longCode_eq`); `folded` holds exactly of the folded (odd) tables (`IsFolded`,
`folded_iff`). Long codes are folded (`longCode_folded`); folded tables have vanishing
Fourier coefficients at sets of even cardinality (`folded_fourier_odd`); distinct long
codes are at relative distance `1/2` (`longCode_dist`); and each long code is the
Hadamard encoding of the unit vector `e_a` (`longCode_hadamard`). -/
structure LongCodeFoldedSpecification (n : ℕ) where
  /-- The long code function: `longCode a` is the table of `a`. -/
  longCode : Fin n → BoolCube n → Bool
  /-- Defining property: the dictator equation `LC(a)(g) = g(a)`. -/
  longCode_eq : ∀ (a : Fin n) (g : BoolCube n), longCode a g = g a
  /-- The folded predicate over tables. -/
  folded : (BoolCube n → Bool) → Prop
  /-- Defining property: folded tables are exactly the odd tables. -/
  folded_iff : ∀ B, folded B ↔ IsFolded n B
  /-- Long codes are folded: every `longCode a` satisfies the folded predicate. -/
  longCode_folded : ∀ a, folded (longCode a)
  /-- **Odd Fourier support.** In `±1` notation through `cubeVal` (`true` is `1` and
  `false` is `-1`), the Fourier expansion of a folded table is supported on sets of odd
  size: `boolFourierCoeff` vanishes at every set `S` with `Even S.card`. -/
  folded_fourier_odd : ∀ B, folded B → ∀ S : Finset (Fin n), Even S.card →
    boolFourierCoeff n (fun x => cubeVal (B x)) S = 0
  /-- Distinct long codes are at relative distance exactly `1/2`: the fraction of cube
  points where the two tables differ is `1/2`. -/
  longCode_dist : ∀ a b, a ≠ b →
    ((Finset.univ.filter (fun g : BoolCube n => longCode a g ≠ longCode b g)).card : ℝ) /
      (Fintype.card (BoolCube n) : ℝ) = 1 / 2
  /-- **Hadamard encoding of a unit vector.** Read in `ZMod 2`, `longCode a g` is the
  inner product of the unit vector `Pi.single a 1` with `g` read as a `0/1` vector. -/
  longCode_hadamard : ∀ (a : Fin n) (g : BoolCube n),
    (if longCode a g then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, (Pi.single a 1 : Fin n → ZMod 2) i * (if g i then 1 else 0)

/-- **Long codes are folded, and distinct labels give tables at distance one half.**
Let `α` be the finite set `Fin n` with `|α| = n`.
The long code `LC(a) : {0,1}^n → {0,1}` of `a : Fin n` is the dictator function on the
`n`-dimensional cube indexed by `a`, `LC(a)(g) = g(a)` for every `g`; a table is folded
(odd) when `B(ḡ) = !(B g)` for every `g`, where `ḡ` is the complement. Long codes are
folded. In `±1` notation, reading `true` as `1` and `false` as `-1` through `cubeVal`,
the Fourier expansion of a folded table is supported on sets of odd size: every Fourier
coefficient at a set of even cardinality vanishes. The long code of `a` is the Hadamard
encoding of the unit vector `e_a`: read in `ZMod 2`, `LC(a)(g)` is the inner product of
`Pi.single a 1` with `g`. Distinct long codes are at relative distance exactly `1/2`.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4), 2001.

Source: R. O'Donnell, "Analysis of Boolean Functions", Cambridge University Press, 2014. -/
public def_wanted longCodeFolded (n : ℕ) : LongCodeFoldedSpecification n

end Cslib.LongCodeFoldedWanted
