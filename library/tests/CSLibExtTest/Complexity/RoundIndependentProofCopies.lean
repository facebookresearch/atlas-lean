/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.RoundIndependentProofCopies
import Mathlib.Tactic.NormNum

open LocalTestWanted Finset
open scoped BigOperators

open Classical in
example {P Γ R Q : Type*} [Fintype P] [Fintype R] [Fintype Q] (T : LocalTest P Γ R Q)
    (inj : ∀ r, Function.Injective (fun i => T.query (r,i))) (a : P → Bool → Γ) :=
  (round_independent_proof_copies (M := Bool) T inj).2.1 a
