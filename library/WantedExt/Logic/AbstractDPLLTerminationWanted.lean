/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.AbstractDPLL.Derivation
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Termination of abstract DPLL with learning

Step `n` goes from state `n` to state `n + 1`. A Basic step changes the trail or leads to
failure, whereas Learn and Forget preserve the trail. Restart needs an explicit label:
restarting on an empty trail and learning an existing clause can give the same state pair.
-/

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

open Classical in
/-- **Termination of abstract DPLL with learning.** Start with an empty trail and any finite
set of input clauses. No infinite sequence of states is a Basic DPLL derivation. With learning,
there is no infinite derivation in which every suffix contains a Basic step. With restarts,
there is no infinite derivation satisfying both of the following conditions:

* Every suffix contains a Basic step or a Restart, excluding a tail of just Learn and Forget.
* For each triple of consecutive restarts, strictly more Basic steps occur between the second
  and third than between the first and second. No comparison is required before the first
  restart or if there are fewer than three restarts.

At each marked step the trail is cleared and the database retained. Each unmarked step must
be legal without Restart. The Basic steps counted are UnitPropagate, Decide, Fail and Backjump.

Source: ATLAS, *Termination of abstract DPLL with learning* (parts 1–3), citing R. Nieuwenhuis,
A. Oliveras and C. Tinelli, *Solving SAT and SAT modulo theories: from an abstract
Davis–Putnam–Logemann–Loveland procedure to DPLL(T)*, J. ACM 53(6), 2006, Theorems 2.10 and
2.11, Definition 2.15 and Theorem 2.16 (not read; unverified). -/
public theorem_wanted not_infiniteDerivation (initial : Finset CNFClause) (states : Nat → State) :
    let basic (n : Nat) := Step .basic (states n) (states (n + 1))
    let count (i j : Nat) := ((Finset.Ioo i j).filter basic).card
    ¬ InfiniteDerivation .basic initial states ∧
    ((∀ i, ∃ n ≥ i, basic n) → ¬ InfiniteDerivation .learning initial states) ∧
    ∀ restart : Nat → Prop,
      let consecutive (i j : Nat) :=
        i < j ∧ restart i ∧ restart j ∧ ∀ n, i < n → n < j → ¬ restart n
      (∀ n, restart n → ∃ trail formula, states n = .active trail formula ∧
        states (n + 1) = .active Trail.empty formula) →
      (∀ n, ¬ restart n → Step .learning (states n) (states (n + 1))) →
      (∀ i, ∃ n ≥ i, basic n ∨ restart n) →
      (∀ i j k, consecutive i j → consecutive j k → count i j < count j k) →
      ¬ InfiniteDerivation .learningWithRestart initial states

end Cslib.Algorithms.SAT.AbstractDPLL
