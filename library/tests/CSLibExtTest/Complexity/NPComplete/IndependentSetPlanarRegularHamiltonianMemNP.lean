/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonianMemNP

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

example : independentSetPlanarRegularHamiltonianDec 4 ∈ Cslib.Complexity.NP :=
  independentSetPlanarRegularHamiltonian_mem_NP 4 (.inl rfl)

example : independentSetPlanarRegularHamiltonianDec 5 ∈ Cslib.Complexity.NP :=
  independentSetPlanarRegularHamiltonian_mem_NP 5 (.inr rfl)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
