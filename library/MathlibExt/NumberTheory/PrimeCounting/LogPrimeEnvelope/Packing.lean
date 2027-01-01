/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import MathlibExt.NumberTheory.CoveringSystem.TrifonovCovering

/-!
# Packing the jumps of a floor sum

Use base 8192. A unit jump at offset `i` contributes a single bit at `13 * i`.
Multiplication by a string of ones takes prefix sums in every position of
the block. A bias of 4096 then lets one simultaneous bit test check the sign
in all positions, provided the unbiased values lie in [-4096, 4096).
-/

@[expose] public section

namespace MetaMathlibExt.LogPrimeEnvelope

/-- Geometric sum with ratio `2 ^ stride`, constructed by doubling. The second
argument is the fuel, which must exceed the binary logarithm of the term count. -/
def series (stride : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, t =>
    if t = 0 then 0 else
      let k := t / 2
      let x := series stride fuel k
      let y := x + (x <<< (k * stride))
      if t % 2 = 0 then y else y + (1 <<< (2 * k * stride))

/-- Initial quotient and subsequent unit jumps of division by `d` in the block
starting at `a` of length `len`. The series has fuel for fewer than 2^22 jumps. -/
def jump (a len d : ℕ) : ℕ :=
  let r := d - a % d
  let c := (len - 1 + a) / d - a / d
  a / d + (series (13 * d) 22 c <<< (13 * r))

/-- Sum of packed jumps over a divisor list. -/
def pack (a len : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => jump a len d + pack a len l

/-- Pack unit steps before the block end, moving earlier steps to offset zero. -/
def step (a len : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l => (if t < a + len then 1 <<< (13 * (t - a)) else 0) + step a len l

/-- Multiply `z` by the string of ones using a shift and an exact division. -/
def spread (len z : ℕ) : ℕ := ((z <<< (13 * len)) - z) / 8191

/-- Check that padding prevents truncated subtraction and that every high bit
is set after taking biased prefix sums. Use `TrifonovCovering.periodicMask`
with period 13 to select those bits. The three lists give positive divisors,
negative divisors and step thresholds, respectively. -/
def good (a len : ℕ) (p m s : List ℕ) : Bool :=
  let mask := TrifonovCovering.periodicMask 13 len <<< 12
  let x := (1 <<< (13 * len + 48)) + 4097 + step a len s + pack a len m
  let y := pack a len p
  decide (y ≤ x) && ((spread len (x - y) &&& mask) == mask)

end MetaMathlibExt.LogPrimeEnvelope
