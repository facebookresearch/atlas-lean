/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WordSurprisal

namespace WordSurprisalTest

open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal

/-- The mass of the end symbol after `u` is the probability of the completed sentence `u`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) : nextSymbolMass P u none = P u :=
  rfl

/-- The mass of a word `w` after `u` is the prefix probability of `u ++ [w]`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) (w : V) :
    nextSymbolMass P u (some w) = prefixProbability P (u ++ [w]) :=
  rfl

/-- The next-symbol probability is the next-symbol mass over the prefix probability. -/
example {V : Type*} (P : PMF (List V)) (u : List V) (w : Option V) :
    nextSymbolProbability P u w = nextSymbolMass P u w / prefixProbability P u :=
  rfl

/-- The prefix probability of `u` is the mass of the sentences that begin with `u`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) :
    prefixProbability P u = P.toOuterMeasure {y | u <+: y} :=
  rfl

/-- At the empty prefix, which has probability one, the next-symbol probability is at most one
and the base-two surprisal is `InformationTheory.surprisal`. -/
example {V : Type*} [Countable V] (P : PMF (List V)) (w : Option V) :
    nextSymbolProbability P [] w ≤ 1 ∧
      wordSurprisal P 2 [] w = InformationTheory.surprisal (nextSymbolProbability P [] w) := by
  have h : 0 < prefixProbability P [] := by
    rw [show prefixProbability P [] = 1 from
      (PMF.toOuterMeasure_apply_eq_one_iff P _).2 fun _ _ => List.nil_prefix]
    exact one_pos
  obtain ⟨-, h1, -, -, h2⟩ := wordSurprisal_spec P 2 one_lt_two [] h w
  exact ⟨h1, h2⟩

end WordSurprisalTest
