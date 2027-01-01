/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetBoxicityTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and
feasible. -/
private theorem dec_bitEncode (i : IndependentSetBoxicityTwoInstance) :
    independentSetBoxicityTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ IndependentSetBoxicityTwoFeasible i := by
  simp [independentSetBoxicityTwoDec, bitDecode_bitEncode]

/-- With no edges, every bound `0 < K ≤ n` gives a yes-instance, however large the binary
vertex count `n` is: distinct points of the line `y = 0` form a rectangle model, and all
vertices form an independent set. -/
example (n K : ℕ) (hk : 0 < K) (hn : K ≤ n) :
    independentSetBoxicityTwoDec (bitEncode ((n, [], K) : IndependentSetBoxicityTwoInstance)) =
      true := by
  have none (u v : Fin n) :
      ¬(Graph ((n, [], K) : IndependentSetBoxicityTwoInstance)).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine (dec_bitEncode _).mpr ⟨⟨⟨List.nodup_nil, by simp⟩, ⟨fun v => ((v.val : ℝ), 0),
    fun v => ((v.val : ℝ), 0), fun v => le_rfl, fun u v huv => ?_⟩, hk, hn⟩,
    Finset.univ, by simpa using hn, fun u _ v _ _ h => none u v h⟩
  refine iff_of_false (none u v) ?_
  simpa [Set.Icc_self, Set.singleton_inter_nonempty, eq_comm] using Fin.val_ne_of_ne huv

/-- The membership theorem, under its full name. -/
example : independentSetBoxicityTwoDec ∈ Cslib.Complexity.NP :=
  independentSetBoxicityTwo_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo
