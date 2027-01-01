/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ExplicitGameVerifier.BitInput

/-! # Bit complexity of explicit Nash verification

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/

@[expose] public section

namespace WantedExt.GameTheory.ExplicitGameVerifier

open MetaMathlibExt.ComplexityTheory
open MathlibExt.GameTheory.ExplicitGame

/-- In the repository's bit-machine model, the explicit rational game
verification language is in `P`. The input includes the entire payoff table,
the rational probabilities of the candidate profile, and an optional rational
additive tolerance. An omitted tolerance means exact equilibrium. Invalid
strings are rejected. This does not claim polynomial verification for a
succinctly represented game without an expectation algorithm.

Derived here as the uniform n-player bit-complexity target, distinct from
the proved rational arithmetic operation count and correctness theorem.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2
for efficient verification in the bimatrix case and §8 for approximate Nash.
-/
theorem_wanted explicit_equilibrium_verification_in_P : verifyBits ∈ P

end WantedExt.GameTheory.ExplicitGameVerifier
