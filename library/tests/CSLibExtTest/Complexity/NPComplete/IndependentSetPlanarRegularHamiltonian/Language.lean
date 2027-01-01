/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Language

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

example (k : ℕ) : independentSetPlanarRegularHamiltonianDec k [] = false := by
  rfl

example (k n : ℕ) (E : List (ℕ × ℕ)) : ¬ WellFormed k (n, E, 0) := by
  intro h
  exact Nat.lt_irrefl 0 h.2.1

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
