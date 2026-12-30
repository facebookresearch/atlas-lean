/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic

public section

namespace WantedExt.Logic.DeterministicThreeCounterMachinesWanted

/-- **Three-counter instruction.** At a fixed source state, an instruction is either
$\mathrm{inc}(r,q)$ or $\mathrm{jzdec}(r,q_0,q_1)$, with targets in the state set $Q$.
The register indices $0,1,2$ denote $\mathsf{a},\mathsf{b},\mathsf{c}$, respectively. -/
inductive Instruction (Q : Type*) where
  /-- **Increment.** Add $1$ to register $r$ and go to state $q$. -/
  | inc (r : Fin 3) (q : Q)
  /-- **Zero test and decrement.** If register $r$ is zero, go to $q_0$ without changing
  any register; otherwise subtract $1$ from $r$ and go to $q_1$. -/
  | jzdec (r : Fin 3) (q₀ q₁ : Q)

end WantedExt.Logic.DeterministicThreeCounterMachinesWanted
