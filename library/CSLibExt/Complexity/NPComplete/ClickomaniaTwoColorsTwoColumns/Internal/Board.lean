/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Base

/-!
# The board of an instance

Items `a`, target `T`, `m` targets `T, 2T, …, mT` (so `a.sum = m * T` in the intended use). Color
`0` is white, color `1` is red. The canonical sizes of the construction are defined here. Modules
that write them out again prove that their board is this one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

/- The margin `Φ`, which bounds every difference of falls between the columns. -/
def margin (S m : ℕ) : ℕ := 8 * S + m * (m + 6) + 16

/- The left column of a verification gadget (target `t`, margin `Φ`) followed by its separator. -/
def gadgetLeft (t Φ m : ℕ) : List ℕ :=
  List.replicate (m + 5) 1 ++ List.replicate (Φ + 1) 0 ++ alt 1 0 (2 * Φ + 1) ++
    List.replicate (4 * Φ + 2 * m + 6) 0 ++ [1] ++ List.replicate (4 * t + Φ + 1) 0

/- The right column of the gadget and its separator; `t'` is the next target (`0` after the last
one). -/
def gadgetRight (t' Φ m : ℕ) : List ℕ :=
  List.replicate 3 1 ++ List.replicate (4 * Φ + 2) 0 ++ alt 1 0 (2 * Φ + 2 * m + 5) ++
    List.replicate (Φ + m + 3) 0 ++ [1] ++ List.replicate (4 * t' + Φ + 1) 0

/- The left column of the board. -/
def leftCol (a : List ℕ) (T m : ℕ) : List ℕ :=
  let S := a.sum
  let Φ := margin S m
  alt 0 1 (2 * m) ++ alt 0 1 (8 * S) ++ List.replicate (4 * S + a.length + Φ + 2) 0 ++
    (List.range m).flatMap fun j => gadgetLeft ((j + 1) * T) Φ m

/- The right column of the board. -/
def rightCol (a : List ℕ) (T m : ℕ) : List ℕ :=
  let S := a.sum
  let Φ := margin S m
  alt 1 0 (2 * m) ++ List.replicate (8 * S) 0 ++ [0] ++
    (a.flatMap fun x => List.replicate (4 * x) 1 ++ [0]) ++ List.replicate (4 * T + Φ + 1) 0 ++
    (List.range m).flatMap fun j => gadgetRight (if j + 1 < m then (j + 2) * T else 0) Φ m

/- The board of the instance: the left column, then the right one, each from the bottom up. Both
start with the checkerboard base of height `2 * m`. Next comes the input region, which holds the
balancer on the left and the stacks of the items on the right, and then the `m` gadgets, each with
its separator on top. -/
def board (a : List ℕ) (T m : ℕ) : List (List ℕ) := [leftCol a T m, rightCol a T m]

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
