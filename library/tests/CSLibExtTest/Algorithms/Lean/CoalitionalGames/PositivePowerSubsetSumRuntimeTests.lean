/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBitCost

/-! Runtime fixtures for the subset-sum decision `positivePower` and its capped form. The
repository's `exactSubsetSum` does not expose its body to the kernel, so, as in its own fixtures,
these run the compiled executor and fail the build on a wrong answer, a wrong counted-event total
or a violated bound. Expected answers come from swing reasoning by hand; expected event totals
were derived by hand from the event formula `exactSubsetSum_time` (phase lists, merge comparisons,
deduplication and target tests) plus `i + 1` countdown steps removing player `i` and the final
addition and comparison, and are also checked against the proved pseudo-polynomial bound. -/

public meta section

open Cslib.Algorithms.Lean.CoalitionalGames

namespace Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSumRuntimeTests

private def check (name : String) (w : List ℕ) (q : ℕ) (k : ℕ) (expected : Bool) (count : ℕ) :
    IO Unit := do
  if h : k < w.length then
    let r := positivePower w q ⟨k, h⟩
    unless r.ret == expected do
      throw (IO.userError s!"{name}: expected {expected}, got {r.ret}")
    unless r.time == count do
      throw (IO.userError s!"{name}: expected {count} events, got {r.time}")
    unless r.time ≤ 2 * w.length + 3 + (7 * w.length + 1) * min q (w.sum + 1) do
      throw (IO.userError s!"{name}: pseudo-polynomial bound violated")
    IO.println s!"{name}: w={w}, q={q}, player={k}, positive={r.ret}, events={r.time}"
  else throw (IO.userError s!"{name}: no player {k}")

private def runAll : IO Unit := do
  -- [3; 2, 1, 1]: every player has positive power.
  check "capstone-A" [2, 1, 1] 3 0 true 24
  check "capstone-B" [2, 1, 1] 3 1 true 27
  check "capstone-C" [2, 1, 1] 3 2 true 28
  -- [5; 1, 1, 1]: the quota exceeds the total weight.
  check "huge-quota" [1, 1, 1] 5 0 false 24
  -- Equal weights [2; 1, 1, 1]: each player is pivotal.
  check "equal-weights" [1, 1, 1] 2 1 true 24
  -- A weightless player is null.
  check "zero-weight" [2, 1, 0] 2 2 false 20
  -- Quota at equality: [4; 2, 2]: player 0 swings {1}.
  check "quota-equality" [2, 2] 4 0 true 12
  -- The reduced PARTITION instances [4; 3, 1, 1, 1, 1] and [5; 3, 3, 2, 1], last voter.
  check "mm-3111" [3, 1, 1, 1, 1] 4 4 true 73
  check "mm-332" [3, 3, 2, 1] 5 3 false 40
  -- Powers-of-two family, k = 6: checks the numeric inequality 2 ^ 6 - 1 ≤ events for this
  -- implementation, not an asymptotic rate.
  let w := 1 :: powersOfTwo 6
  if h : 0 < w.length then
    let r := positivePower w (2 ^ 6) ⟨0, h⟩
    unless 2 ^ 6 - 1 ≤ r.time do throw (IO.userError "powers-of-two lower bound violated")
    IO.println s!"powers-of-two k=6: positive={r.ret}, events={r.time}"
  -- Capping [10; 100, 3, 7], player 1: 3 capping comparisons, 2 countdown steps, 15 subset-sum
  -- events on the other capped weights [10, 7], 2 final events: 22. Bit charge: capping
  -- (7+4)+(2+4)+(3+4) = 24, countdown 2 * size 3 = 4, then (15 + 2) * size 20 = 85: 113.
  let v : List ℕ := [100, 3, 7]
  if h : 1 < v.length then
    let r := positivePowerCapped v 10 ⟨1, h⟩
    unless r.ret == true && r.time == 22 do
      throw (IO.userError s!"capped: got {r.ret}, {r.time} events")
    let c := bitCharge v 10 ⟨1, h⟩
    unless c == 113 do throw (IO.userError s!"capped: bit charge {c}")
    unless c ≤ (v.map Nat.size).sum + v.length * Nat.size 10 + v.length * Nat.size v.length +
        (v.length + 3 + (7 * v.length + 1) * 10) * Nat.size (2 * 10) do
      throw (IO.userError "capped: bit-charge bound violated")
    IO.println s!"capped: positive={r.ret}, events={r.time}, bitCharge={c}"
  -- Counter boundary q = 1, n = 5, player 4: the countdown reaches counters 4, 3, 2, 1, 0, and
  -- 4 is not below 2q = 2, so the countdown is charged size 5 = 3 per step (15), not size 2.
  -- Capping 5 * (size 0 + size 1) = 5; subset sum on [0, 0, 0, 0] with target 0: 22 events,
  -- plus 2 final events, at size 2 = 2: 48. Total 68; at size (2q) per countdown step it would
  -- have been 63, an undercount.
  let z : List ℕ := [0, 0, 0, 0, 0]
  if h : 4 < z.length then
    let r := positivePowerCapped z 1 ⟨4, h⟩
    unless r.ret == false && r.time == 5 + 5 + 22 + 2 do
      throw (IO.userError s!"boundary: got {r.ret}, {r.time} events")
    let c := bitCharge z 1 ⟨4, h⟩
    unless c == 68 do throw (IO.userError s!"boundary: bit charge {c}")
    unless (4 + 1) * Nat.size z.length > (4 + 1) * Nat.size (2 * 1) do
      throw (IO.userError "boundary: counter charge not above the 2q charge")
    IO.println s!"boundary: positive={r.ret}, events={r.time}, bitCharge={c}"

private def runBoundaries : IO Unit := do
  -- Out-of-range removal returns the junk value (0, w) after w.length steps.
  let r := removeAt [7] 1
  unless r.ret == (0, [7]) && r.time == 1 do
    throw (IO.userError s!"removeAt out of range: got {r.ret}, {r.time}")
  -- The degenerate quota 0 answers true, although [0, 0) holds no sum.
  let v : List ℕ := [7]
  if h : 0 < v.length then
    let p := positivePower v 0 ⟨0, h⟩
    unless p.ret == true do throw (IO.userError "quota 0: expected true")
    IO.println s!"boundaries: removeAt [7] 1 = {r.ret}, quota 0 answer = {p.ret}"

#eval runAll
#eval runBoundaries

end Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSumRuntimeTests
