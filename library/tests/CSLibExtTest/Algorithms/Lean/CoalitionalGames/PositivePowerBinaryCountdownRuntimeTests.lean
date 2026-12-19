/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdown

/-! Runtime fixtures for the capped decision with a binary countdown. The repository's
`exactSubsetSum` does not expose its body to the kernel, so, as in
`PositivePowerSubsetSumRuntimeTests`, these run the compiled executor and fail the build on a wrong
answer, a wrong counted-event total or a violated bound. Each case checks the answer against
`positivePowerCapped`, the event total against `positivePowerCapped`'s total with the unary
countdown `i + 1` replaced by `size i + 3 i + 1 - ones(i)` (countdown totals from an independent
simulation of the counter), the charge against `bitCharge` with `(i + 1) · size n` replaced by the
same countdown total, and both proved bounds. -/

public meta section

open Cslib.Algorithms.Lean.CoalitionalGames
open Cslib.Algorithms.Lean.CoalitionalGames.BinaryCounter

namespace Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdownRuntimeTests

private def check (name : String) (w : List ℕ) (q k : ℕ) (expected : Bool) (countdown : ℕ) :
    IO Unit := do
  if h : k < w.length then
    let i : Fin w.length := ⟨k, h⟩
    let r := positivePowerCappedBin w q i
    let old := positivePowerCapped w q i
    unless r.ret == expected && old.ret == expected do
      throw (IO.userError s!"{name}: expected {expected}, got {r.ret} (unary {old.ret})")
    unless r.time + (k + 1) == old.time + countdown do
      throw (IO.userError s!"{name}: events {r.time}, unary {old.time}, countdown {countdown}")
    let c := bitChargeBin w q i
    unless c + (k + 1) * Nat.size w.length == bitCharge w q i + countdown do
      throw (IO.userError s!"{name}: charge {c} vs unary {bitCharge w q i}")
    unless c ≤ (w.map Nat.size).sum + w.length * Nat.size q + 4 * w.length +
        (w.length + 3 + (7 * w.length + 1) * q) * Nat.size (2 * q) do
      throw (IO.userError s!"{name}: bitChargeBin_le violated")
    unless c ≤ (w.map Nat.size).sum + 29 * w.length * q * Nat.size q do
      throw (IO.userError s!"{name}: explicit bound violated")
    IO.println s!"{name}: n={w.length}, q={q}, i={k}, positive={r.ret}, events={r.time}, \
      charge={c}, unary charge={bitCharge w q i}"
  else throw (IO.userError s!"{name}: no player {k}")

private def runAll : IO Unit := do
  -- q = 1, n = 1025 unit weights, i = 2 ^ 10: countdown 11 + 3072 = 3083, against the unary
  -- charge 1025 · size 1025 = 11275.
  check "q1-large-n" (List.replicate 1025 1) 1 1024 true 3083
  -- i = 0: empty counter, one zero test, no decrement: countdown 0 + 1 = 1.
  check "index-zero" (List.replicate 1025 1) 1 0 true 1
  -- Capping on: [10; 100, 3, 7], player 1: countdown size 1 + 3 = 4.
  check "cap-on" [100, 3, 7] 10 1 true 4
  -- False case with capping on: [3; 5, 7, 0], the weightless player 2: countdown 2 + 6 = 8.
  check "cap-on-false" [5, 7, 0] 3 2 false 8
  -- False case at the old counter boundary q = 1, n = 5, player 4: countdown 3 + 12 = 15.
  check "zeros-false" [0, 0, 0, 0, 0] 1 4 false 15

#eval runAll

end Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdownRuntimeTests
