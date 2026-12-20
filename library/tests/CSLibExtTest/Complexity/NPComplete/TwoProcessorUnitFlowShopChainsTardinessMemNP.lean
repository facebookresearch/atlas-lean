/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP

/-!
# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP: tests

The raw check on three jobs `0, 1, 2` due at `1, 3, 4`. With the chain `0 → 2` and the bound
`K = 1`, it accepts the schedule that starts job `j` at `j` on `M₁` and at `j + 1` on `M₂`, and it
rejects the same certificate with two jobs starting together on `M₁`. With `K = 0`, it rejects the
numbers of that schedule, and also numbers that claim job `0` on time. With `K = 2`, it rejects a
schedule that starts job `2` on `M₁` before job `0` completes on `M₂`, and accepts that schedule
without the arc. It rejects two arcs into one job even when the schedule respects both, and an
undecodable certificate. Without arcs, it rejects starting times on `M₁` that write the number `2`
in two ways: the raw payloads are distinct, but the multiplicity check reads them in canonical
form.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

-- Jobs `0, 1, 2` due at `1, 3, 4`, with the arcs `arcs` and the bound `K`.
private abbrev dueOneThreeFour (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([1, 3, 4], arcs, K)

-- Job `j` starts at `j` on `M₁` and at `j + 1` on `M₂`, so only job `0`, due at `1` and complete
-- at `2`, is late; `E = (2, 3, 4)`, the slack is `0` and `Z = 1 + 3 + 4 + 1 = 9`.
private abbrev staircase : List ℕ × List ℕ × List ℕ × ℕ × ℕ :=
  ([0, 1, 2], [1, 2, 3], [2, 3, 4], 0, 9)

-- The staircase passes with the chain `0 → 2` and `K = 1`; starting jobs `0` and `1` both at `0`
-- on `M₁` fails.
example : checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 1)) (bitEncode staircase) = true ∧
    checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 1))
      (bitEncode (([0, 0, 2], [1, 2, 3], [2, 3, 4], 0, 9) :
        List ℕ × List ℕ × List ℕ × ℕ × ℕ)) = false := by
  refine ⟨?_, by decide⟩
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- With `K = 0` the numbers of the staircase cannot balance: `E` sums to `9`, while `Z = 8`.
-- Claiming `E₀ = 1` instead fails `S₂₀ < E₀`.
example : checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 0))
      (bitEncode (([0, 1, 2], [1, 2, 3], [2, 3, 4], 0, 8) :
        List ℕ × List ℕ × List ℕ × ℕ × ℕ)) = false ∧
    checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 0))
      (bitEncode (([0, 1, 2], [1, 2, 3], [1, 3, 4], 0, 8) :
        List ℕ × List ℕ × List ℕ × ℕ × ℕ)) = false := by
  refine ⟨?_, by decide⟩
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Job `2` starts at `1` on `M₁`, while job `0` runs on `M₂` from `1` to `2`; jobs `0` and `1` are
-- one unit late each, so `E = (2, 4, 4)` and `Z = 8 + 2 = 10`. Only the arc fails.
private abbrev early : List ℕ × List ℕ × List ℕ × ℕ × ℕ := ([0, 2, 1], [1, 3, 2], [2, 4, 4], 0, 10)

-- `early` fails with the arc and passes without it. The arcs `(0, 2)` and `(1, 2)` both end at job
-- `2`: a schedule that respects both, with jobs `0` and `2` one unit late, fails, since the
-- instance is malformed. A lone continuation bit decodes as no certificate.
example : checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 2)) (bitEncode early) = false ∧
    checkRaw (bitEncode (dueOneThreeFour [] 2)) (bitEncode early) = true ∧
    checkRaw (bitEncode (dueOneThreeFour [(0, 2), (1, 2)] 2))
      (bitEncode (([0, 1, 3], [1, 2, 4], [2, 3, 5], 0, 10) :
        List ℕ × List ℕ × List ℕ × ℕ × ℕ)) = false ∧
    checkRaw (bitEncode (dueOneThreeFour [(0, 2)] 1)) [true] = false := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Starting times on `M₁` written as the payloads `()`, `(false, true)` and `(false)`: the last two
-- are distinct payloads that both decode to `2`. With `S₂ = (1, 3, 4)` every job is one unit late,
-- so `E = (2, 4, 5)` and `Z = 8 + 3 = 11`; only the repeated starting time fails, and the starting
-- times `(0, 1, 2)` pass.
private abbrev startsTwice : List Bool :=
  (([[], [false, true], [false]] : List (List Bool)).map delimit).flatten

example : Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false startsTwice
      [true, true] = true ∧
    checkRaw (bitEncode (dueOneThreeFour [] 3))
      (delimit startsTwice ++ bitEncode (([1, 3, 4], [2, 4, 5], 0, 11) :
        List ℕ × List ℕ × ℕ × ℕ)) = false ∧
    checkRaw (bitEncode (dueOneThreeFour [] 3))
      (bitEncode (([0, 1, 2], [1, 3, 4], [2, 4, 5], 0, 11) :
        List ℕ × List ℕ × List ℕ × ℕ × ℕ)) = true := by
  refine ⟨by decide, by decide, ?_⟩
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP
