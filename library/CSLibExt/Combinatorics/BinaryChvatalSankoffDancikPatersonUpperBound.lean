/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.BinaryChvatalSankoffLuekerUpperBound

/-!
# Dančík–Paterson upper bound for the binary Chvátal–Sankoff constant

The bound follows from Lueker's stronger upper bound on the same constant.
The source credit for the statement is inherited (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

/-- **Statement of the Dančík–Paterson upper bound.** The proposition that the binary
Chvátal–Sankoff constant $\gamma$ satisfies $\gamma \le 0.837623$. Here $\gamma$ is the limit
inferior, as $n \to \infty$, of $\mathbb{E}[L_n]/n$, where $L_n$ is the length of a longest common
subsequence of two independent uniformly random binary strings of length $n$. -/
def dancikPatersonUpperBound : Prop :=
  C31a ≤ (837623 : ℝ) / 1000000

/-- **Dančík–Paterson upper bound for the binary Chvátal–Sankoff constant.** The binary
Chvátal–Sankoff constant $\gamma$ satisfies $\gamma \le 0.837623$, where $\gamma$ is the limit
inferior, as $n \to \infty$, of $\mathbb{E}[L_n]/n$ and $L_n$ is the length of a longest common
subsequence of two independent uniformly random binary strings of length $n$.

Source: Dančík--Paterson (1995), catalogue upper bound `0.837623`. -/
theorem dancikPatersonUpperBound_wanted : dancikPatersonUpperBound := by
  have h : C31a ≤ (826280 : ℝ) / 1000000 := luekerUpperBound_wanted
  exact h.trans (by norm_num)

end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
