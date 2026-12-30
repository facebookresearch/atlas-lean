/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode
public import Mathlib.Computability.RE

/-! # Functionality of arbitrary word-labelled transducers

Source: Berstel, *Transductions and Context-Free Languages*, electronic edition,
<http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>, IV.1.
-/

@[expose] public section

namespace WantedExt.Computability

open Cslib.Automata

/-- The single-valuedness predicate of the full finite word-labelled
transducer encoding is computable. The input can contain empty-input
edges, arbitrary whole-word labels, and arbitrary finite sets of final
states. The result includes rejecting malformed codes. The proved bounded
check for letter-input normalized tables is not itself a decision procedure
for these arbitrary inputs.

Derived here as the computability target on an explicit finite encoding,
not merely classical inhabitance of `Decidable`.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1 and Theorem 1.2, including the normalization and empty-input discussion.
-/
theorem_wanted word_transducer_functionality_computable :
    ComputablePred WordTransducer.FunctionalCode

end WantedExt.Computability
