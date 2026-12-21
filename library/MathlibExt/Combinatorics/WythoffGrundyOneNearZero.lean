/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# A row-rank transducer for the first two Grundy classes of Wythoff's game

The letters track successive smaller heap sizes in the two classes. Each consumed letter
settles a short interval of coordinates; pairing the smaller endpoints found in that interval
produces the letters for later ranks. Diagonals and unsettled larger endpoints are stored
relative to the current rank and the last larger zero endpoint, respectively.
-/

namespace MetaMathlibExt
namespace WythoffRank

set_option maxRecDepth 8192

private abbrev Letter := Fin 8
private abbrev State := Fin 173
private abbrev History := Letter × Letter
private abbrev Descriptor := ℤ × ℤ × Option ℤ

private def alphabet : Array Descriptor := #[
  (1, -1, some (-1)), (1, 0, some 0), (1, 1, none), (1, 2, some 1),
  (2, -1, none), (2, 0, some 0), (2, 1, none), (2, 1, some 1)]

private def desc (c : Letter) : Descriptor := alphabet[c.val]!
private def stride (c : Letter) := (desc c).1
private def offset (c : Letter) := (desc c).2.1
private def ban (c : Letter) := (desc c).2.2
private def shift (h : History) (c : Letter) : History := (h.2, c)

-- One eight-bit mask for each two-letter history.
private def grammar : Array Nat := #[
  0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 190, 190, 160, 4, 0, 0, 0, 0, 0, 22, 32, 0, 0, 0,
  0, 0, 0, 0, 32, 0, 16, 240, 32, 64, 2, 2, 0, 4, 0, 16, 96, 64, 7, 2, 0, 4, 0, 0, 0, 0,
  0, 6, 0, 4, 0, 0, 32, 0, 0, 0, 0, 0]
private def allowed (h : History) (c : Letter) : Bool :=
  grammar[h.1.val * 8 + h.2.val]!.testBit c.val

private structure Window where
  mex : ℤ
  tail : List ℤ
  upper₀ : List ℤ
  upper₁ : List ℤ
  prev : ℤ
  pending₀ : List (ℤ × ℤ)
  pending₁ : List (ℤ × Option ℤ)
  deriving DecidableEq, Inhabited

private structure Node where
  w : Window
  input : History
  output : History
  debt : Nat
  deriving Inhabited

-- This enumeration is data, not a premise: closure is checked against `tick` below.
private def nodes : Array Node := #[
  ⟨⟨-1, [0], [-5, -2, 0], [-5, -4, 1], 0, [], []⟩, (4, 1), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (4, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, -1], 0, [(0, 1)], []⟩, (1, 5), (4, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 6), (4, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 7), (4, 7), 0⟩,
  ⟨⟨-3, [-2, -1, 0], [-5, -2, 0], [-4, -2, 1], 0, [], []⟩, (4, 1), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, -1], 0, [], []⟩, (4, 2), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, 0], 0, [], []⟩, (4, 3), (2, 5), 0⟩,
  ⟨⟨-3, [-2, -1, 0], [-3, 0], [-5, -3, 0], -1, [], [(0, none)]⟩, (4, 4), (2, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -3, -2], -1, [], [(0, none)]⟩, (4, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -3, -1], -1, [], [(0, none)]⟩, (4, 7), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-4, -3, 1], 0, [], []⟩, (5, 1), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -3, 1], 0, [], []⟩, (5, 2), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -3, 2], 0, [], []⟩, (5, 3), (2, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -4, -1], -1, [], [(0, none)]⟩, (5, 4), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, -4, 1], -1, [], [(0, none)]⟩, (5, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -4, 1], -1, [], [(0, none)]⟩, (5, 7), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, -3, 1], -1, [], [(0, none)]⟩, (6, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -3, 1], -1, [], [(0, none)]⟩, (6, 7), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, 1], 0, [], []⟩, (7, 2), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, -4, -2], 0, [], []⟩, (1, 4), (4, 1), 1⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, -3, -2], 0, [], []⟩, (1, 5), (4, 1), 0⟩,
  ⟨⟨-4, [-3, -2, -1, 0], [-5, -3, 0], [-5, -2, 2], 0, [], []⟩, (1, 6), (4, 1), 0⟩,
  ⟨⟨-4, [-3, -2, -1, 1], [-5, -3, 0], [-5, -2, 3], 0, [], []⟩, (1, 7), (4, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-5, -4, 1], 0, [], []⟩, (2, 5), (4, 1), 1⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, -3, 1], 0, [], []⟩, (3, 6), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -3, -2], 0, [], []⟩, (4, 1), (4, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-5, -4, 1], 0, [], []⟩, (5, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -3, 1], 0, [], []⟩, (7, 2), (4, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (5, 4), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 6), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-1, 1], 0, [(0, 1)], []⟩, (3, 6), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, -1], 0, [(0, 1)], []⟩, (4, 0), (5, 4), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 1), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 2), (5, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (5, 1), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (7, 2), (5, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-5, -1, 1], 0, [], []⟩, (5, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -1, 0], 0, [], []⟩, (5, 2), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -1, 1], 0, [], []⟩, (7, 2), (4, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-5, -2, 1], 0, [], []⟩, (2, 5), (4, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-4, 1], 0, [(0, 2)], []⟩, (4, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, 1], 0, [(0, 2)], []⟩, (4, 2), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, 2], 0, [(0, 2)], []⟩, (4, 3), (4, 1), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -1], -1, [], []⟩, (4, 4), (1, 6), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, 1], -1, [], []⟩, (4, 5), (1, 6), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, 1], -1, [], []⟩, (4, 7), (1, 6), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-5, -4, 1], 0, [], []⟩, (5, 1), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -4, 1], 0, [], []⟩, (5, 2), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -4, 2], 0, [], []⟩, (5, 3), (1, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -1], -1, [], []⟩, (5, 4), (1, 5), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, 1], -1, [], []⟩, (5, 5), (1, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, 1], -1, [], []⟩, (5, 7), (1, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -4, -1], -1, [], [(0, none)]⟩, (6, 5), (1, 5), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -3, -1], -1, [], [(0, none)]⟩, (6, 7), (1, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-4, -3, 1], 0, [], []⟩, (7, 2), (1, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 2)], []⟩, (5, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 0], 0, [(0, 2)], []⟩, (5, 2), (4, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-2, 0], -1, [], []⟩, (5, 4), (1, 6), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-2, 1], -1, [], []⟩, (6, 5), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, -1], 0, [(0, 1)], []⟩, (1, 4), (1, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-5, 1], 0, [(0, 1)], []⟩, (1, 5), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, 1], 0, [(0, 1)], []⟩, (1, 6), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, 1], 0, [(0, 1)], []⟩, (1, 7), (1, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (1, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (1, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (2, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-5, -2, 0], -1, [], [(0, none)]⟩, (5, 4), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, -2, 1], -1, [], [(0, none)]⟩, (6, 5), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-4, -2, 1], -1, [], [(0, none)]⟩, (6, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -1], 0, [(0, 1)], []⟩, (0, 4), (2, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, -1], 0, [(0, 1)], []⟩, (1, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 6), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 7), (2, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -3, -2], 0, [], []⟩, (1, 4), (5, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-4, -2, 1], 0, [], []⟩, (2, 5), (5, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-4, -3, 1], 0, [], []⟩, (2, 5), (5, 1), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -3, 1], 0, [], []⟩, (2, 6), (5, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (1, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (1, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-5, -2, 0], -1, [], [(0, none)]⟩, (5, 4), (1, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (6, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, -1], 0, [(0, 1)], []⟩, (1, 5), (6, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 6), (6, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 7), (6, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (6, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-1, 1], 0, [(0, 1)], []⟩, (3, 6), (6, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 1), (6, 7), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (5, 1), (6, 7), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (7, 2), (6, 7), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (5, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (5, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 6), (5, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-1, 1], 0, [(0, 1)], []⟩, (3, 6), (5, 7), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, -1], 0, [(0, 1)], []⟩, (4, 0), (5, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 1), (5, 7), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 2), (5, 7), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (5, 1), (5, 7), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (7, 2), (5, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (5, 1), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (5, 2), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, -1], 0, [(0, 1)], []⟩, (2, 5), (5, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -3, -2], 0, [], []⟩, (4, 0), (5, 1), 0⟩,
  ⟨⟨-3, [-2, -1, 0], [-5, -2, 0], [-4, -2, 1], 0, [], []⟩, (4, 1), (5, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, -1], 0, [], []⟩, (4, 2), (5, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (5, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (5, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 2)], []⟩, (4, 1), (5, 3), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, 1], 0, [(0, 2)], []⟩, (4, 2), (5, 3), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-3, 2], 0, [(0, 2)], []⟩, (4, 3), (5, 3), 0⟩,
  ⟨⟨0, [], [-3, 0], [-4, -1], -1, [], []⟩, (4, 4), (3, 6), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-4, 1], -1, [], []⟩, (4, 5), (3, 6), 0⟩,
  ⟨⟨0, [], [-3, 0], [-4, 1], -1, [], []⟩, (4, 7), (3, 6), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 2)], []⟩, (5, 1), (5, 3), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 0], 0, [(0, 2)], []⟩, (5, 2), (5, 3), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 2)], []⟩, (5, 3), (5, 3), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-2, 0], -1, [], []⟩, (5, 4), (3, 6), 0⟩,
  ⟨⟨0, [], [-3, 0], [-2, -1], -1, [], []⟩, (5, 5), (3, 6), 0⟩,
  ⟨⟨0, [], [-3, 0], [-2, 0], -1, [], []⟩, (5, 7), (3, 6), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-2, 1], -1, [], []⟩, (6, 5), (3, 6), 0⟩,
  ⟨⟨0, [], [-3, 0], [-2, 1], -1, [], []⟩, (6, 7), (3, 6), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 2)], []⟩, (7, 2), (5, 3), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -3, -2], 0, [], []⟩, (1, 4), (4, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-4, -3, 1], 0, [], []⟩, (2, 5), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -3, 1], 0, [], []⟩, (2, 6), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -3, -2], 0, [], []⟩, (4, 0), (4, 1), 0⟩,
  ⟨⟨-3, [-2, -1, 0], [-5, -2, 0], [-4, -2, 1], 0, [], []⟩, (4, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, -1], 0, [], []⟩, (4, 2), (4, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (4, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (4, 1), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (4, 0), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (4, 0), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 2)], []⟩, (4, 1), (5, 2), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -4, 1], 0, [], []⟩, (4, 2), (1, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -4, 2], 0, [], []⟩, (4, 3), (1, 4), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, -1], -1, [], []⟩, (4, 4), (1, 4), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, 1], -1, [], []⟩, (4, 5), (1, 4), 0⟩,
  ⟨⟨0, [], [-3, 0], [-5, 1], -1, [], []⟩, (4, 7), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (5, 1), (1, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 0], 0, [], []⟩, (5, 2), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-5, -2, 0], -1, [], [(0, none)]⟩, (5, 4), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-5, -1, 1], 0, [], []⟩, (5, 1), (1, 4), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-5, -1, 0], 0, [], []⟩, (5, 2), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-3, 0], [-2, 0], -1, [], []⟩, (5, 4), (1, 4), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-2, 1], -1, [], []⟩, (6, 5), (1, 4), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 6), (2, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-5, -1], 0, [(0, 1)], []⟩, (0, 4), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, -1], 0, [(0, 1)], []⟩, (1, 5), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 6), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 7), (6, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-1, 1], 0, [(0, 1)], []⟩, (3, 6), (6, 5), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 1), (6, 5), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (5, 1), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (7, 2), (6, 5), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-4, -2, 1], 0, [], []⟩, (3, 6), (5, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-4, -3, 1], 0, [], []⟩, (5, 1), (5, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -2, 1], 0, [], []⟩, (7, 2), (5, 1), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-4, -1, 1], 0, [], []⟩, (7, 2), (5, 1), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-2, 1], 0, [(0, 1)], []⟩, (2, 5), (4, 7), 0⟩,
  ⟨⟨0, [], [-5, -3, 0], [-1, 1], 0, [(0, 1)], []⟩, (3, 6), (4, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 1)], []⟩, (4, 1), (4, 7), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (5, 1), (4, 7), 0⟩,
  ⟨⟨0, [], [-5, -2, 0], [-1, 1], 0, [(0, 1)], []⟩, (7, 2), (4, 7), 0⟩,
  ⟨⟨-1, [0], [-5, -2, 0], [-3, 1], 0, [(0, 2)], []⟩, (4, 1), (4, 3), 0⟩,
  ⟨⟨-1, [0], [-3, 0], [-5, -2, 1], -1, [], [(0, none)]⟩, (6, 5), (1, 4), 0⟩,
  ⟨⟨-2, [-1, 0], [-5, -3, 0], [-2, 0], 0, [(0, 1)], []⟩, (1, 4), (1, 4), 0⟩,
  ⟨⟨-1, [0], [-5, -3, 0], [-4, -2, 1], 0, [], []⟩, (2, 5), (4, 1), 0⟩]

private def node (s : State) := nodes[s.val]!

-- Byte c stores one plus the successor index, or zero for a forbidden input.
private def arcs : Array Nat := #[
  0x504030200000000, 0xb000a0908070600, 0x1100100f0e0d0c00, 0x1300120000000000,
  0x140000, 0x1817161500000000, 0x190000000000, 0x1a000000000000, 0x1b00, 0x1c00,
  0x1d0000, 0x1e00000000, 0x201f0000000000, 0x21000000000000, 0x242322, 0x2500,
  0x260000, 0x282700, 0x290000, 0x2a0000000000, 0x30002f2e2d2c2b00, 0x3600353433323100,
  0x3800370000000000, 0x390000, 0x3c003b3a00, 0x3d0000000000, 0x41403f3e00000000,
  0x4200000000, 0x430000000000, 0xb000a0908070600, 0x4600454400, 0x470000000000,
  0x480000000000, 0x4900000000, 0x4d4c4b4a00000000, 0x4e0000000000, 0x4f00000000,
  0x500000000000, 0x4f00000000, 0x52510000000000, 0x500000000000, 0x5500545300,
  0x5958575600000000, 0x5a0000000000, 0x5b000000000000, 0x5c00, 0x5d00, 0x5e0000,
  0x5f00000000, 0x61600000000000, 0x62000000000000, 0x656463, 0x6600, 0x670000,
  0x696800, 0x1d0000, 0x6a0000000000, 0x4f00000000, 0x52510000000000, 0x6d6c6b,
  0x6f6e00, 0x7500747372717000, 0x7b007a7978777600, 0x7d007c0000000000, 0x7e0000,
  0xb000a0908070600, 0x4600454400, 0x7f00000000, 0x81800000000000, 0x848382, 0x868500,
  0x888700, 0x8900, 0xb000a0908070600, 0x1100100f0e0d0c00, 0x1300120000000000, 0x140000,
  0x4600454400, 0x8e008d8c8b8a0100, 0x9100908f00, 0x9400939200, 0x950000000000,
  0x7f00000000, 0x81800000000000, 0x848382, 0xb000a0908070600, 0x1100100f0e0d0c00,
  0x1300120000000000, 0x140000, 0x4600454400, 0x480000000000, 0x4d4c4b4a00000000,
  0x4f00000000, 0x500000000000, 0xb000a0908070600, 0x4600454400, 0x470000000000,
  0x480000000000, 0x4900000000, 0x4d4c4b4a00000000, 0x4e0000000000, 0x4f00000000,
  0x500000000000, 0x4a00000000, 0x964e0000000000, 0xf000d0c00, 0x9700000000,
  0x1817161500000000, 0x190000000000, 0x7f00000000, 0x81800000000000,
  0x9b9a999800000000, 0x9c0000000000, 0x9d000000000000, 0x9e00, 0x9f00, 0xa00000,
  0x4f00000000, 0x52510000000000, 0xa1000000000000, 0x6d6c6b, 0xa200, 0xa30000,
  0x6f6e00, 0xa40000, 0x500000000000, 0x8e008d8c8b8a0100, 0x9400939200, 0x950000000000,
  0x9700000000, 0x1817161500000000, 0x190000000000, 0x7f00000000, 0x81800000000000,
  0x7f00000000, 0x81800000000000, 0x9b9a999800000000, 0xa50000000000, 0xa6000000000000,
  0xa700, 0xa800, 0xa90000, 0x7f00000000, 0x81800000000000, 0x848382, 0x4f00000000,
  0x52510000000000, 0x6d6c6b, 0x6f6e00, 0x470000000000, 0xaa00, 0xb000a0908070600,
  0x1100100f0e0d0c00, 0x1300120000000000, 0x140000, 0x4600454400, 0x480000000000,
  0x4d4c4b4a00000000, 0x4f00000000, 0x500000000000, 0xab0000000000, 0xac00000000,
  0x2a0000000000, 0xad0000000000, 0x4600454400, 0x480000000000, 0x4d4c4b4a00000000,
  0x4f00000000, 0x500000000000, 0x9b9a999800000000, 0x868500, 0xb000a0908070600,
  0x9100908f00]

private def code (s : State) (c : Letter) : Nat := (arcs[s.val]! >>> (8 * c.val)) % 256
private def dest (s : State) (c : Letter) : State := ⟨(code s c - 1) % 173, by omega⟩

private structure Scan where
  prev : ℤ
  left : List (ℤ × ℤ)
  right : List (ℤ × Option ℤ)
  emitted : List Letter
  deriving Inhabited

private def encode (d : Descriptor) : Option Letter :=
  if d == desc 0 then some 0 else
  if d == desc 1 then some 1 else
  if d == desc 2 then some 2 else
  if d == desc 3 then some 3 else
  if d == desc 4 then some 4 else
  if d == desc 5 then some 5 else
  if d == desc 6 then some 6 else
  if d == desc 7 then some 7 else
  none

private def scanAt (b₀ b₁ : List ℤ) (gap : ℤ) (st : Scan) (t : ℤ) : Option Scan := do
  let z := t - gap - 6
  let low := !b₀.contains z
  let k := if low then some ((st.left.length : ℤ) - st.right.length) else none
  let left := if low then st.left ++ [(t, t - st.prev)] else st.left
  let right := if b₁.contains z then st.right else st.right ++ [(t, k)]
  let prev := if low then t else st.prev
  match left, right with
  | (a, step) :: as, (x, k') :: xs =>
    let c ← encode (step, x - a, k')
    return ⟨prev, as, xs, st.emitted ++ [c]⟩
  | _, _ => return ⟨prev, left, right, st.emitted⟩

private structure Result where
  w : Window
  out : List Letter
  diag : ℤ
  upper : ℤ
  deriving Inhabited

private def insertOrd (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrd x ys

private def scanList (b₀ b₁ : List ℤ) (gap : ℤ) : List ℤ → Scan → Option Scan
  | [], st => some st
  | t :: ts, st => match scanAt b₀ b₁ gap st t with
    | none => none
    | some st' => scanList b₀ b₁ gap ts st'

private def tick (w : Window) (c : Letter) : Option Result := do
  let gap := stride c + 1
  let b₀ := w.upper₀.map (· - gap) ++ [0]
  let old := w.upper₁.map (· - gap)
  let e := offset c
  -- All searches have explicit failure cases. Closure proves they never fail on admissible edges.
  let candidates := (List.range 9).map (fun t => w.mex + t)
  let j ← candidates.find? fun i =>
    !(w.tail.contains i || old.contains (e + i) || ban c == some i)
  let h := e + j
  let future := insertOrd j w.tail
  let m ← candidates.find? (fun i => !future.contains i)
  let b₁ := insertOrd h old
  let st ← scanList b₀ b₁ gap ((List.range gap.toNat).map (fun t => (t : ℤ) + 1))
    (⟨w.prev, w.pending₀, w.pending₁, []⟩ : Scan)
  let tail := (future.filter (m < ·)).map (· - 1)
  let next : Window := ⟨m - 1, tail, b₀.filter (-6 < ·), b₁.filter (-6 < ·), st.prev - gap,
    st.left.map (fun p => (p.1 - gap, p.2)), st.right.map (fun p => (p.1 - gap, p.2))⟩
  return ⟨next, st.emitted, j, h⟩

private def result (s : State) (c : Letter) : Result := ((tick (node s).w c).getD default)

private def follows : History → List Letter → Bool
  | _, [] => true
  | h, c :: cs => allowed h c && follows (shift h c) cs

private def ending (h : History) (cs : List Letter) : History := cs.foldl shift h

private def edgeOK (s : State) (c : Letter) : Bool :=
  let a := node s
  if !allowed a.input c then code s c == 0 else
  let b := node (dest s c)
  match tick a.w c with
  | none => false
  | some r =>
    let e := offset c
    let gap := stride c + 1
    decide (1 ≤ code s c ∧ code s c ≤ 173) && decide (r.w = b.w) && b.input == shift a.input c &&
      follows a.output r.out && b.output == ending a.output r.out &&
      decide (a.debt + r.out.length ≥ 1 + b.debt ∧ e * e + r.upper * r.upper ≤ 17 ∧
        -6 - gap < e + a.w.mex ∧ -6 < r.upper ∧ -6 < e + 1 + (b.w.mex + 1) ∧
        -4 ≤ r.diag ∧ 0 < gap ∧ 0 < stride c ∧ 0 < stride c + e - offset a.input.2)

set_option maxHeartbeats 2400000 in
-- Check every allowed and forbidden input at all 173 states.
private theorem closure : ∀ s : State, ∀ c : Letter, edgeOK s c = true := by
  decide

private def initialWord : List Letter := [5, 7, 2, 5, 4, 1, 4, 1, 6, 7, 2, 5, 1, 4]

private theorem startOK : follows (node 0).input initialWord = true ∧
    ending (node 0).input initialWord = (node 0).output ∧
    1 + (node 0).debt ≤ initialWord.length := by decide

private structure EdgeFacts (s : State) (c : Letter) : Prop where
  input : (node (dest s c)).input = shift (node s).input c
  output : (node (dest s c)).output = ending (node s).output (result s c).out
  word : follows (node s).output (result s c).out = true
  potential : 1 + (node (dest s c)).debt ≤ (node s).debt + (result s c).out.length
  dist : offset c * offset c + (result s c).upper * (result s c).upper ≤ 17

private theorem edgeFacts (s : State) (c : Letter) (h : allowed (node s).input c = true) :
    EdgeFacts s c := by
  have H := closure s c
  simp only [edgeOK, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at H
  cases ht : tick (node s).w c with
  | none => simp [ht] at H
  | some r =>
    simp only [ht, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
    constructor <;> (try simp only [result, ht, Option.getD_some]) <;> tauto

private theorem follows_append (h : History) (u v : List Letter) :
    follows h (u ++ v) = (follows h u && follows (ending h u) v) := by
  induction u generalizing h with
  | nil => simp [follows, ending]
  | cons c cs ih => simp [follows, ending, ih, Bool.and_assoc]

private structure Config where
  state : State
  queue : List Letter

private def valid (p : Config) : Prop :=
  follows (node p.state).input p.queue = true ∧
    ending (node p.state).input p.queue = (node p.state).output ∧
    1 + (node p.state).debt ≤ p.queue.length

private def next (p : Config) : Config :=
  let c := p.queue.headD 0
  ⟨dest p.state c, p.queue.tail ++ (result p.state c).out⟩

private theorem next_valid (p : Config) (hp : valid p) : valid (next p) := by
  obtain ⟨s, q⟩ := p
  cases q with
  | nil => have := hp.2.2; simp at this
  | cons c cs =>
    change (allowed (node s).input c && follows (shift (node s).input c) cs) = true ∧
      ending (shift (node s).input c) cs = (node s).output ∧
      1 + (node s).debt ≤ cs.length + 1 at hp
    obtain ⟨hab, hEnd, hLen⟩ := hp
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    have E := edgeFacts s c ha
    let t := dest s c
    let o := (result s c).out
    change follows (node t).input (cs ++ o) = true ∧
      ending (node t).input (cs ++ o) = (node t).output ∧ 1 + (node t).debt ≤ (cs ++ o).length
    rw [E.input, follows_append, hb, hEnd, E.word]
    refine ⟨rfl, ?_, ?_⟩
    · rw [E.output, ending, List.foldl_append]
      change ending (ending _ cs) _ = _
      rw [hEnd]
    · rw [List.length_append]
      have := E.potential
      dsimp only [o, t]
      omega

private def run : ℕ → Config
  | 0 => ⟨0, initialWord⟩
  | n + 1 => next (run n)

private theorem run_valid (n : ℕ) : valid (run n) := by
  induction n with
  | zero => exact startOK
  | succ n ih => exact next_valid _ ih

private def letter (n : ℕ) := (run n).queue.headD 0

private theorem queue_ne_nil (n : ℕ) : (run n).queue ≠ [] := by
  have h := (run_valid n).2.2
  rintro he
  rw [he] at h
  simp at h

private theorem letter_allowed (n : ℕ) : allowed (node (run n).state).input (letter n) = true := by
  have h := (run_valid n).1
  cases hq : (run n).queue with
  | nil => exact (queue_ne_nil n hq).elim
  | cons c cs =>
    rw [hq] at h
    exact (by simpa [letter, hq] using (Bool.and_eq_true_iff.mp h).1)

private theorem queue_letter (n i : ℕ) (hi : i < (run n).queue.length) :
    letter (n + i) = (run n).queue[i]! := by
  induction i generalizing n with
  | zero => cases h : (run n).queue <;> simp_all [letter]
  | succ i ih =>
    cases hq : (run n).queue with
    | nil => simp [hq] at hi
    | cons c cs =>
      have hc : i < cs.length := by simpa [hq] using hi
      have hnext : (run (n + 1)).queue = cs ++ (result (run n).state c).out := by
        simp [run, next, hq]
      have hi' : i < (run (n + 1)).queue.length := by rw [hnext, List.length_append]; omega
      rw [show n + (i + 1) = n + 1 + i by omega, ih (n + 1) hi', hnext]
      simp [List.getElem?_append_left hc, hc]

-- Smaller endpoints produced by one output word, in the coordinates of its starting point.
private def block (a : ℤ) : List Letter → List (ℤ × ℤ)
  | [] => []
  | c :: cs =>
    let b := a + stride c
    (b, b + offset c) :: block b cs

private def finish (a : ℤ) (cs : List Letter) := cs.foldl (fun b c => b + stride c) a

private def anchor (w : Window) := w.prev - (w.pending₀.map Prod.snd).sum

private def tr (a : ℤ) (xs : List ℤ) := xs.map (a + ·)
private def span (a : ℤ) (n : ℕ) := (List.range n).map (fun i => a + i)

private def highs (w : Window) (one : Bool) := if one then w.upper₁ else w.upper₀
private def holes (w : Window) (one : Bool) :=
  if one then w.pending₁.map Prod.fst else w.pending₀.map Prod.fst
private def select (one : Bool) (p : ℤ × ℤ) := if one then p.2 else p.1

-- Count each coordinate with multiplicity. The pending coordinates go on the opposite side
-- of the equality: they have been scanned but have not yet appeared in paired output.
private def coordLaw (s : State) (c : Letter) (one : Bool) : Prop :=
  let w := (node s).w
  let w' := (node (dest s c)).w
  let r := result s c
  let g := stride c + 1
  let u := if one then r.upper else 0
  let newLows := (block (anchor w) r.out).map (select one)
  (tr 6 (highs w one) ++ [6 + g + u] ++ newLows ++ tr g (holes w' one)).Perm
    (span 1 g.toNat ++ tr (6 + g) (highs w' one) ++ holes w one)

private def diagLaw (s : State) (c : Letter) : Prop :=
  let w := (node s).w
  let w' := (node (dest s c)).w
  (w.tail ++ [(result s c).diag]).Perm
    (span w.mex (1 + w'.mex - w.mex).toNat ++ tr 1 w'.tail)

private def smallLaw (s : State) (c : Letter) : Prop :=
  let w := (node s).w
  let w' := (node (dest s c)).w
  let r := result s c
  let g := stride c + 1
  finish (anchor w) r.out = g + anchor w' ∧ w.mex ≤ r.diag ∧ w.mex ≤ 1 + w'.mex ∧
    r.upper = offset c + r.diag ∧ ban c ≠ some r.diag ∧
    (∀ i ∈ span w.mex (r.diag - w.mex).toNat,
      i ∈ w.tail ∨ g + offset c + i ∈ w.upper₁ ∨ ban c = some i)

private instance (s : State) (c : Letter) (one : Bool) : Decidable (coordLaw s c one) := by
  unfold coordLaw; infer_instance
private instance (s : State) (c : Letter) : Decidable (diagLaw s c) := by
  unfold diagLaw; infer_instance
private instance (s : State) (c : Letter) : Decidable (smallLaw s c) := by
  unfold smallLaw; infer_instance

set_option maxHeartbeats 2400000 in
-- Check the three multiset equalities separately on each admissible edge.
private theorem local_laws : ∀ (s : State) (c : Letter), allowed (node s).input c = true →
    coordLaw s c false ∧ coordLaw s c true ∧ diagLaw s c ∧ smallLaw s c := by decide

private def seedLow₀ : List ℤ := [0, 1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22,
  24, 25, 27, 29, 30, 32, 33, 35, 37, 38, 40, 42, 43, 45, 46]
private def seedLow₁ : List ℤ := [0, 2, 3, 4, 5, 9, 10, 11, 12, 13, 15, 17, 18, 22, 23,
  24, 26, 27, 28, 30, 32, 34, 35, 36, 38, 39, 42, 43, 44, 46]
private def seedHigh₁ : List ℤ := [1, 2, 6, 8, 7, 14, 16, 19, 21, 20, 25, 29, 31, 33, 37,
  40, 41, 45, 47, 50, 49, 55, 58, 60, 63, 61, 69, 71, 70, 76]
private def seedLow (one : Bool) := if one then seedLow₁ else seedLow₀
private def seedHigh (one : Bool) : List ℤ :=
  if one then seedHigh₁ else seedLow₀.zipWith (· + ·) (span 0 30)
private def seedRows (one : Bool) := (seedLow one).zip (seedHigh one)
private def seedDiags (one : Bool) := (seedRows one).map (fun p => p.2 - p.1)

private def seedCoord (one : Bool) : Prop :=
  (seedLow one ++ (block 46 initialWord).map (select one) ++ seedHigh one ++
    tr 69 (holes (node 0).w one)).Perm
    (span 0 70 ++ [if one then 2 else 0] ++ tr 75 (highs (node 0).w one))

private instance (one : Bool) : Decidable (seedCoord one) := by unfold seedCoord; infer_instance

private theorem seed_window : seedCoord false ∧ seedCoord true ∧
    (seedDiags true).Perm (span 0 (30 + (node 0).w.mex).toNat ++ tr 30 (node 0).w.tail) ∧
    finish 46 initialWord = 69 + anchor (node 0).w := by decide

private def seedGreedy (r : Fin 30) (one : Bool) : Prop :=
  let a := (seedLow one)[r.val]!
  let b := (seedHigh one)[r.val]!
  let old := (seedLow one).take r.val ++ (seedHigh one).take r.val
  let ds := (seedDiags one).take r.val
  let zs := (seedLow₀ ++ (block 46 initialWord).map Prod.fst).zipIdx
  a ≤ b ∧ a ∉ old ∧ b ∉ old ∧ b - a ∉ ds ∧ (∀ z ∈ span 0 a.toNat, z ∈ old) ∧
    (if one then (a, (b - a).toNat) ∉ zs ∧ (∀ d ∈ span 0 (b - a).toNat,
      d ∈ ds ∨ a + d ∈ old ∨ (a, d.toNat) ∈ zs) else b - a = r.val)

private instance (r : Fin 30) (b : Bool) : Decidable (seedGreedy r b) := by
  unfold seedGreedy; infer_instance

private theorem seed_rows_correct : ∀ r : Fin 30, seedGreedy r false ∧ seedGreedy r true ∧
    (seedLow₁[r.val]! - seedLow₀[r.val]!) ^ 2 + (seedHigh₁[r.val]! - (seedHigh false)[r.val]!) ^ 2
      ≤ 17 := by decide

-- Origins just before the next rank. In particular, zero's new upper is always six past the
-- new cutoff, even on an edge which emits no letters.
private def state (n : ℕ) := (run n).state
private def window (n : ℕ) := (node (state n)).w
private def stepResult (n : ℕ) := result (state n) (letter n)
private def gap (n : ℕ) := stride (letter n) + 1
private def cut : ℕ → ℤ
  | 0 => 69
  | n + 1 => cut n + gap n

private theorem state_next (n : ℕ) : state (n + 1) = dest (state n) (letter n) := rfl

private def newUpper (n : ℕ) (b : Bool) : ℤ :=
  cut (n + 1) + 6 + (if b then (stepResult n).upper else 0)

private def newLows (n : ℕ) (b : Bool) : List ℤ :=
  tr (cut n) ((block (anchor (window n)) (stepResult n).out).map (select b))

private def allCoords (b : Bool) : ℕ → List ℤ
  | 0 => seedLow b ++ (block 46 initialWord).map (select b) ++ seedHigh b
  | n + 1 => allCoords b n ++ [newUpper n b] ++ newLows n b

private def allDiags : ℕ → List ℤ
  | 0 => seedDiags true
  | n + 1 => allDiags n ++ [30 + (n : ℤ) + (stepResult n).diag]

private theorem stride_cases (c : Letter) : stride c = 1 ∨ stride c = 2 := by
  revert c; decide

private theorem cut_bound (n : ℕ) : 69 + 2 * (n : ℤ) ≤ cut n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [cut, gap, Nat.cast_succ]
    rcases stride_cases (letter n) with h | h <;> omega

private theorem count_tr (a : ℤ) (xs : List ℤ) (z : ℤ) :
    (tr a xs).count z = xs.count (z - a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((a + x) :: tr a xs).count z = (x :: xs).count (z - a)
    simp only [List.count_cons, ih, beq_iff_eq]
    by_cases h : a + x = z
    · subst z; simp
    · simp [h, show x ≠ z - a by omega]

private theorem count_span (a : ℤ) (n : ℕ) (z : ℤ) :
    (span a n).count z = if a ≤ z ∧ z < a + n then 1 else 0 := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    have e : span a (n + 1) = span a n ++ [a + n] := by simp [span, List.range_succ]
    rw [e, List.count_append, ih]
    simp only [List.count_cons, List.count_nil, Nat.zero_add, Nat.cast_succ, beq_iff_eq]
    split_ifs <;> omega

private theorem delta_perm (n : ℕ) (b : Bool) : coordLaw (state n) (letter n) b := by
  have h := local_laws (state n) (letter n) (letter_allowed n)
  cases b with
  | false => exact h.1
  | true => exact h.2.1

-- At every coordinate the full endpoint history, with its unmatched lows restored, is exactly
-- the settled prefix (including the repeated seed coordinate) plus the retained upper window.
private theorem full_coords (n : ℕ) (b : Bool) (z : ℤ) :
    (allCoords b n).count z + (tr (cut n) (holes (window n) b)).count z =
    (if 0 ≤ z ∧ z ≤ cut n then 1 else 0) + (if (if b then 2 else 0 : ℤ) = z then 1 else 0) +
      (tr (cut n + 6) (highs (window n) b)).count z := by
  induction n with
  | zero =>
    have hs : seedCoord b := by
      cases b with
      | false => exact seed_window.1
      | true => exact seed_window.2.1
    let d : ℤ := if b then 2 else 0
    have hc : (span 0 70).count z = (if 0 ≤ z ∧ z ≤ 69 then 1 else 0) := by
      rw [count_span]
      change (if 0 ≤ z ∧ z < 70 then 1 else 0) = (if 0 ≤ z ∧ z ≤ 69 then 1 else 0 : ℕ)
      split_ifs <;> omega
    have hd : [d].count z = (if d = z then 1 else 0) := by by_cases he : d = z <;> simp [he]
    have h := hs.count_eq z
    change (seedLow b ++ (block 46 initialWord).map (select b) ++ seedHigh b ++
      tr 69 (holes (node 0).w b)).count z =
      (span 0 70 ++ [d] ++ tr 75 (highs (node 0).w b)).count z at h
    change (seedLow b ++ (block 46 initialWord).map (select b) ++ seedHigh b).count z +
      (tr 69 (holes (node 0).w b)).count z =
      (if 0 ≤ z ∧ z ≤ 69 then 1 else 0) + (if d = z then 1 else 0) +
        (tr 75 (highs (node 0).w b)).count z
    simp only [List.count_append, hc, hd] at h
    simp only [List.count_append]
    omega
  | succ n ih =>
    let g := gap n
    let w := window n
    let v := window (n + 1)
    let p := (block (anchor w) (stepResult n).out).map (select b)
    let u : ℤ := if b then (stepResult n).upper else 0
    have perm := delta_perm n b
    change (tr 6 (highs w b) ++ [6 + g + u] ++ p ++ tr g (holes v b)).Perm
      (span 1 g.toNat ++ tr (6 + g) (highs v b) ++ holes w b) at perm
    have del := perm.count_eq (z - cut n)
    have hg : 0 ≤ g := by rcases stride_cases (letter n) with h | h <;> simp [g, gap, h]
    have hc := cut_bound n
    have e₁ : z - cut n - 6 = z - (cut n + 6) := by omega
    have e₂ : z - cut n - g = z - (cut n + g) := by omega
    have e₃ : z - cut n - (6 + g) = z - (cut n + g + 6) := by omega
    have e₄ : 6 + g + u = z - cut n ↔ cut n + g + 6 + u = z := by omega
    simp only [List.count_append, List.count_cons, List.count_nil, Nat.zero_add, count_tr,
      count_span, Int.toNat_of_nonneg hg, e₁, e₂, e₃, beq_iff_eq, e₄] at del
    simp only [count_tr] at ih
    change ((allCoords b n ++ [cut n + g + 6 + u] ++ tr (cut n) p).count z +
      (tr (cut n + g) (holes v b)).count z) = _
    simp only [List.count_append, List.count_cons, List.count_nil, Nat.zero_add, count_tr,
      beq_iff_eq, cut]
    change _ = (if 0 ≤ z ∧ z ≤ cut n + g then 1 else 0) + _ + _
    dsimp only [v, w, p, g, u] at del hg ⊢
    split_ifs at * <;> omega

private theorem mex_range : ∀ s : State, -4 ≤ (node s).w.mex ∧ (node s).w.mex ≤ 0 := by decide

private theorem full_diags (n : ℕ) (z : ℤ) : (allDiags n).count z =
    (if 0 ≤ z ∧ z < 30 + (n : ℤ) + (window n).mex then 1 else 0) +
      ((window n).tail.count (z - (30 + (n : ℤ)))) := by
  induction n with
  | zero =>
    have e : (node 0).w.mex = -1 := by decide
    have h := seed_window.2.2.1.count_eq z
    simpa only [allDiags, window, state, run, Nat.cast_zero, add_zero, List.count_append,
      count_span, count_tr, e, show (0 + ((30 + (-1) : ℤ).toNat : ℤ)) = 30 + -1 by decide] using h
  | succ n ih =>
    have H := local_laws (state n) (letter n) (letter_allowed n)
    have per := H.2.2.1
    let w := window n
    let v := window (n + 1)
    let base := 30 + (n : ℤ)
    change (w.tail ++ [(stepResult n).diag]).Perm
      (span w.mex (1 + v.mex - w.mex).toNat ++ tr 1 v.tail) at per
    have hm : w.mex ≤ 1 + v.mex := H.2.2.2.2.2.1
    have hbase : 0 ≤ base + w.mex := by
      have Hm : -4 ≤ w.mex := (mex_range (state n)).1
      dsimp only [base]; omega
    have h := per.count_eq (z - base)
    have h₁ : z - base - 1 = z - (base + 1) := by omega
    have h₂ : (stepResult n).diag = z - base ↔ base + (stepResult n).diag = z := by omega
    simp only [List.count_append, List.count_cons, List.count_nil, Nat.zero_add, count_tr,
      count_span, Int.toNat_of_nonneg (by omega : 0 ≤ 1 + v.mex - w.mex), h₁, beq_iff_eq, h₂] at h
    rw [allDiags, List.count_append, ih]
    change _ = (if 0 ≤ z ∧ z < 30 + ((n + 1 : ℕ) : ℤ) + v.mex then 1 else 0) + _
    simp only [List.count_cons, List.count_nil, Nat.zero_add, Nat.cast_add, Nat.cast_one,
      beq_iff_eq]
    dsimp only [base, v, w] at *
    simp only [add_assoc, sub_sub] at *
    split_ifs at * <;> omega

private def pastA : ℕ → ℤ
  | 0 => 46
  | n + 1 => pastA n + stride (letter n)

private def produced (n : ℕ) := n + (run n).queue.length

private def agrees (n : ℕ) (q : List Letter) :=
  ∀ i < q.length, letter (n + i) = q[i]!

private theorem agrees_tail {n : ℕ} {c : Letter} {cs : List Letter} (h : agrees n (c :: cs)) :
    agrees (n + 1) cs := by
  intro i hi
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by simpa using hi)

private theorem finish_eq {n : ℕ} {cs : List Letter} (h : agrees n cs) :
    finish (pastA n) cs = pastA (n + cs.length) := by
  induction cs generalizing n with
  | nil => simp [finish]
  | cons c cs ih =>
    have hc : letter n = c := by simpa using h 0 (by simp)
    have H := ih (agrees_tail h)
    simpa [finish, pastA, hc, Nat.add_assoc, Nat.add_comm 1] using H

private theorem output_sync (n : ℕ) : agrees (produced n) (stepResult n).out ∧
    produced (n + 1) = produced n + (stepResult n).out.length := by
  cases hq : (run n).queue with
  | nil => exact (queue_ne_nil n hq).elim
  | cons c cs =>
    have hnext : (run (n + 1)).queue = cs ++ (stepResult n).out := by
      simp [run, next, stepResult, state, letter, hq]
    have hprod : produced n = n + (cs.length + 1) := by simp [produced, hq]
    constructor
    · intro i hi
      have hj : cs.length + i < (run (n + 1)).queue.length := by
        rw [hnext, List.length_append]; omega
      have he := queue_letter (n + 1) (cs.length + i) hj
      rw [hnext] at he
      rw [hprod, show n + (cs.length + 1) + i = n + 1 + (cs.length + i) by omega]
      simpa [getElem!_pos, List.getElem_append_right, hi] using he
    · simp [produced, hq, hnext]; omega

private theorem frontier_anchor (n : ℕ) : pastA (produced n) = cut n + anchor (window n) := by
  induction n with
  | zero =>
    have e := finish_eq (cs := initialWord) (n := 0) (fun i hi => queue_letter 0 i hi)
    exact e.symm.trans seed_window.2.2.2
  | succ n ih =>
    obtain ⟨hs, hp⟩ := output_sync n
    rw [hp, ← finish_eq hs, ih, cut]
    have E := (local_laws (state n) (letter n) (letter_allowed n)).2.2.2.1
    have translate (a v : ℤ) (cs : List Letter) : finish (a + v) cs = a + finish v cs := by
      induction cs generalizing v with
      | nil => rfl
      | cons c cs hi => simpa [finish, add_assoc] using hi (v + stride c)
    rw [translate]
    change cut n + finish _ _ = (cut n + gap n) + _
    rw [show finish (anchor (window n)) (stepResult n).out = gap n + anchor (window (n + 1)) from E]
    omega

private def seg {α : Type} (f : ℕ → α) (i : ℕ) : ℕ → List α
  | 0 => []
  | k + 1 => f i :: seg f (i + 1) k

private theorem seg_split {α : Type} (f : ℕ → α) (i j k : ℕ) :
    seg f i (j + k) = seg f i j ++ seg f (i + j) k := by
  induction j generalizing i with
  | zero => simp [seg]
  | succ j ih =>
    rw [Nat.succ_add]
    change f i :: seg f (i + 1) (j + k) = f i :: (seg f (i + 1) j ++ seg f (i + (j + 1)) k)
    rw [ih, show i + 1 + j = i + (j + 1) by omega]

private theorem mem_seg {α : Type} (f : ℕ → α) (i k : ℕ) (a : α) :
    a ∈ seg f i k ↔ ∃ j, i ≤ j ∧ j < i + k ∧ f j = a := by
  induction k generalizing i with
  | zero => simp [seg]; omega
  | succ k ih =>
    rw [seg, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, hj', rfl⟩)
      · exact ⟨i, le_rfl, by omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, hl, hu, rfl⟩
      by_cases hj : j = i
      · subst j; exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, by omega, rfl⟩

private def lowerS (b : Bool) (n : ℕ) : ℤ :=
  pastA (n + 1) + (if b then offset (letter n) else 0)

private def lowI (b : Bool) (i : ℕ) : ℤ :=
  if i < 30 then (seedLow b)[i]! else lowerS b (i - 30)
private def highI (b : Bool) (i : ℕ) : ℤ :=
  if i < 30 then (seedHigh b)[i]! else newUpper (i - 30) b
private def diagI (i : ℕ) : ℤ := highI true i - lowI true i

private theorem cut_eq (n : ℕ) : cut n = pastA n + 23 + n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [cut, pastA, gap, Nat.cast_succ, ih]; ring

private theorem diag_eq (n : ℕ) : diagI (30 + n) = 30 + (n : ℤ) + (stepResult n).diag := by
  have h : (stepResult n).upper = offset (letter n) + (stepResult n).diag :=
    (local_laws (state n) (letter n) (letter_allowed n)).2.2.2.2.2.2.1
  simp [diagI, highI, lowI, lowerS, newUpper, cut_eq, h]; ring

private theorem block_eq (b : Bool) {n : ℕ} {cs : List Letter} (h : agrees n cs) :
    (block (pastA n) cs).map (select b) = seg (lowI b) (30 + n) cs.length := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    have h₀ : letter n = c := by simpa using h 0 (by simp)
    have ht := ih (agrees_tail h)
    simp only [block, List.map_cons, List.length_cons, seg]
    congr 1
    · cases b <;> simp [select, lowI, lowerS, pastA, h₀]
    · simpa only [pastA, h₀, Nat.add_assoc] using ht

private theorem block_shift (b : Bool) (d a : ℤ) (cs : List Letter) :
    tr d ((block a cs).map (select b)) = (block (d + a) cs).map (select b) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    change (d + select b (_, _)) :: tr d ((block _ cs).map (select b)) = _
    simp only [block, List.map_cons, ih, add_assoc]
    cases b <;> simp [select]

private theorem newLows_eq (n : ℕ) (b : Bool) : newLows n b =
    seg (lowI b) (30 + produced n) (stepResult n).out.length := by
  rw [newLows, block_shift, ← frontier_anchor, block_eq b (output_sync n).1]

private theorem initial_prefix : ∀ b : Bool,
    seg (lowI b) 0 30 = seedLow b ∧ seg (highI b) 0 30 = seedHigh b := by decide

private theorem coords_by_rank (n : ℕ) (b : Bool) (z : ℤ) : (allCoords b n).count z =
    (seg (lowI b) 0 (30 + produced n)).count z + (seg (highI b) 0 (30 + n)).count z := by
  induction n with
  | zero =>
    have hs := block_eq b (cs := initialWord) (n := 0) (fun i hi => queue_letter 0 i hi)
    change (seedLow b ++ (block 46 initialWord).map (select b) ++ seedHigh b).count z =
      (seg (lowI b) 0 (30 + initialWord.length)).count z + (seg (highI b) 0 30).count z
    rw [seg_split, (initial_prefix b).1, (initial_prefix b).2]
    simp only [Nat.add_zero, pastA] at hs
    rw [hs]; simp [List.count_append, add_assoc]
  | succ n ih =>
    have hu : highI b (30 + n) = newUpper n b := by simp [highI]
    rw [allCoords, newLows_eq, (output_sync n).2, ← Nat.add_assoc,
      seg_split (lowI b) 0 (30 + produced n), show 30 + (n + 1) = (30 + n) + 1 by omega,
      seg_split (highI b) 0 (30 + n) 1]
    simp only [Nat.zero_add, seg, hu, List.count_append, ih]; omega

private theorem diags_by_rank (n : ℕ) : allDiags n = seg diagI 0 (30 + n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [allDiags, ih, show 30 + (n + 1) = (30 + n) + 1 by omega,
      seg_split diagI 0 (30 + n) 1]
    simp only [Nat.zero_add, seg, diag_eq]

private theorem state_bounds : ∀ s : State,
    (∀ b : Bool, (∀ i ∈ highs (node s).w b, -6 < i) ∧ (∀ i ∈ holes (node s).w b, i = 0)) ∧
    (∀ i ∈ (node s).w.tail, -4 ≤ i) := by decide

private theorem settled (b : Bool) (z : ℤ) (hz : 0 ≤ z) (N : ℕ) : ∃ n, N ≤ n ∧
    (seg (lowI b) 0 (30 + produced n)).count z + (seg (highI b) 0 (30 + n)).count z =
      1 + (if (if b then 2 else 0 : ℤ) = z then 1 else 0) := by
  let n := N + z.toNat + 5
  have hn : N ≤ n := by dsimp only [n]; omega
  have hc : z < cut n := by have := cut_bound n; dsimp only [n] at *; omega
  have hw := (state_bounds (state n)).1 b
  have e₁ : z - cut n ∉ holes (window n) b := fun h => by have := hw.2 _ h; omega
  have e₂ : z - (cut n + 6) ∉ highs (window n) b := fun h => by have := hw.1 _ h; omega
  refine ⟨n, hn, ?_⟩
  have hz' : 0 ≤ z ∧ z ≤ cut n := ⟨hz, hc.le⟩
  simpa only [coords_by_rank, count_tr, List.count_eq_zero.mpr e₁, List.count_eq_zero.mpr e₂,
    hz', true_and, ↓reduceIte, add_zero] using full_coords n b z

private theorem diag_settled (z : ℤ) (hz : 0 ≤ z) (N : ℕ) : ∃ n, N ≤ n ∧
    (seg diagI 0 (30 + n)).count z = 1 := by
  let n := N + z.toNat + 5
  have hn : N ≤ n := by dsimp only [n]; omega
  have h₁ : z < 30 + (n : ℤ) + (window n).mex := by
    have hm : -4 ≤ (window n).mex := (mex_range (state n)).1
    dsimp only [n] at *; omega
  have h₂ : z - (30 + (n : ℤ)) ∉ (window n).tail := fun h => by
    have := (state_bounds (state n)).2 _ h
    dsimp only [n] at *; omega
  refine ⟨n, hn, ?_⟩
  have hz' : 0 ≤ z ∧ z < 30 + (n : ℤ) + (window n).mex := ⟨hz, h₁⟩
  simpa only [diags_by_rank, List.count_eq_zero.mpr h₂, hz', true_and, ↓reduceIte, add_zero] using
    full_diags n z

private theorem hit {α : Type} [DecidableEq α] (f : ℕ → α) {s n i : ℕ}
    (h₁ : s ≤ i) (h₂ : i < s + n) : 1 ≤ (seg f s n).count (f i) :=
  List.count_pos_iff.mpr ((mem_seg ..).mpr ⟨i, h₁, h₂, rfl⟩)

private theorem two_hits {α : Type} [DecidableEq α] (f : ℕ → α) {n i j : ℕ}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) (eq : f i = f j) : 2 ≤ (seg f 0 n).count (f i) := by
  have aux (a b : ℕ) (hab : a < b) (hb : b < n) (h : f a = f b) :
      2 ≤ (seg f 0 n).count (f a) := by
    have p : 1 ≤ (seg f 0 b).count (f a) := hit f (Nat.zero_le _) (by omega)
    have q : 1 ≤ (seg f b (n - b)).count (f a) := by rw [h]; exact hit f le_rfl (by omega)
    have split : seg f 0 n = seg f 0 b ++ seg f b (n - b) := by
      simpa [Nat.add_sub_of_le hb.le] using seg_split f 0 b (n - b)
    rw [split, List.count_append]; omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux _ _ h hj eq
  · rw [eq]; exact aux _ _ h hi eq.symm

private theorem seed_dup (b : Bool) : lowI b (if b then 1 else 0) = (if b then 2 else 0) ∧
    highI b (if b then 1 else 0) = (if b then 2 else 0) := by cases b <;> decide

private theorem produced_ge (n : ℕ) : n ≤ produced n := Nat.le_add_right _ _

private theorem coord_cover (b : Bool) (z : ℤ) (hz : 0 ≤ z) :
    ∃ i, z = lowI b i ∨ z = highI b i := by
  obtain ⟨n, _, h⟩ := settled b z hz 0
  by_contra! hn
  have h₁ : z ∉ seg (lowI b) 0 (30 + produced n) := fun he => by
    obtain ⟨j, _, _, e⟩ := (mem_seg ..).mp he
    exact (hn j).1 e.symm
  have h₂ : z ∉ seg (highI b) 0 (30 + n) := fun he => by
    obtain ⟨j, _, _, e⟩ := (mem_seg ..).mp he
    exact (hn j).2 e.symm
  rw [List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂] at h
  omega

private theorem coord_inj (b : Bool) (z : ℤ) (hz : 0 ≤ z) (i j : ℕ)
    (hi : z = lowI b i ∨ z = highI b i) (hj : z = lowI b j ∨ z = highI b j) : i = j := by
  by_contra hn
  obtain ⟨n, hN, h⟩ := settled b z hz (i + j + 2)
  let d : ℕ := if b then 1 else 0
  have hD : d ≤ 1 := by cases b <;> decide
  have p := produced_ge n
  have one (t : ℕ) (ht : t ≤ n) :
      (z = lowI b t → 1 ≤ (seg (lowI b) 0 (30 + produced n)).count z) ∧
      (z = highI b t → 1 ≤ (seg (highI b) 0 (30 + n)).count z) :=
    ⟨fun e => by rw [e]; exact hit (lowI b) (Nat.zero_le _) (by omega),
      fun e => by rw [e]; exact hit (highI b) (Nat.zero_le _) (by omega)⟩
  have two (t v : ℕ) (ht : t ≤ n) (hv : v ≤ n) (hne : t ≠ v) :
      (z = lowI b t → z = lowI b v → 2 ≤ (seg (lowI b) 0 (30 + produced n)).count z) ∧
      (z = highI b t → z = highI b v → 2 ≤ (seg (highI b) 0 (30 + n)).count z) :=
    ⟨fun e f => by rw [e]; exact two_hits (lowI b) (by omega) (by omega) hne (e.symm.trans f),
      fun e f => by rw [e]; exact two_hits (highI b) (by omega) (by omega) hne (e.symm.trans f)⟩
  have oi := one i (by omega)
  have oj := one j (by omega)
  have ij := two i j (by omega) (by omega) hn
  by_cases he : (if b then 2 else 0 : ℤ) = z
  · simp [he] at h
    have dl : z = lowI b d := he.symm.trans (seed_dup b).1.symm
    have du : z = highI b d := he.symm.trans (seed_dup b).2.symm
    have od := one d (by omega)
    have hd₁ := od.1 dl
    have hd₂ := od.2 du
    have bad (t : ℕ) (ht : t ≤ n) (hne : t ≠ d) (which : z = lowI b t ∨ z = highI b t) : False := by
      have td := two t d ht (by omega) hne
      rcases which with l | u
      · have := td.1 l dl; omega
      · have := td.2 u du; omega
    by_cases hdi : i = d
    · exact bad j (by omega) (by omega) hj
    · exact bad i (by omega) hdi hi
  · simp [he] at h
    rcases hi with l | u <;> rcases hj with l' | u' <;> grind

private def adjacent (m c : Letter) : Prop :=
  -stride m ≤ offset m ∧ offset m ≤ stride c ∧
    ban m = (if offset m = -stride m then some (-1) else if offset m = 0 then some 0
      else if offset m = stride c then some 1 else none) ∧
    0 < stride c + offset c - offset m

private abbrev prevLaw (s : State) (c : Letter) := adjacent (node s).input.2 c

private instance (m c : Letter) : Decidable (adjacent m c) := by
  unfold adjacent; infer_instance
private theorem prev_checked : ∀ (s : State) (c : Letter), allowed (node s).input c = true →
    prevLaw s c := by decide

private theorem next_input (n : ℕ) : (node (state (n + 1))).input.2 = letter n :=
  congrArg Prod.snd (edgeFacts (state n) (letter n) (letter_allowed n)).input

private theorem bracket (n : ℕ) : -stride (letter n) ≤ offset (letter n) ∧
    offset (letter n) ≤ stride (letter (n + 1)) ∧ ban (letter n) =
      (if offset (letter n) = -stride (letter n) then some (-1) else if offset (letter n) = 0
       then some 0 else if offset (letter n) = stride (letter (n + 1)) then some 1 else none) ∧
    0 < stride (letter (n + 1)) + offset (letter (n + 1)) - offset (letter n) := by
  simpa only [prevLaw, adjacent, next_input] using
    prev_checked (state (n + 1)) (letter (n + 1)) (letter_allowed (n + 1))

private theorem low_succ (b : Bool) (i : ℕ) : lowI b i < lowI b (i + 1) := by
  by_cases h : i < 30
  · have H : ∀ (b : Bool) (r : Fin 30), lowI b r < lowI b (r.val + 1) := by decide
    exact H b ⟨i, h⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    have hn := (bracket n).2.2.2
    have hs := stride_cases (letter (n + 1))
    cases b <;> simp [lowI, lowerS, pastA, Nat.add_assoc] <;> omega

private theorem low_mono (b : Bool) : StrictMono (lowI b) := strictMono_nat_of_lt_succ (low_succ b)

private theorem low_nn (b : Bool) (i : ℕ) : 0 ≤ lowI b i := by
  have h := (low_mono b).monotone (Nat.zero_le i)
  have e : lowI b 0 = 0 := by cases b <;> decide
  rwa [e] at h

private theorem zero_diag (i : ℕ) : highI false i = lowI false i + i := by
  by_cases h : i < 30
  · have H : ∀ r : Fin 30, highI false r = lowI false r + r.val := by decide
    exact H ⟨i, h⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    simp [highI, lowI, lowerS, newUpper, cut_eq]; ring

private theorem row_order (b : Bool) (i : ℕ) : lowI b i ≤ highI b i := by
  cases b with
  | false => rw [zero_diag]; omega
  | true =>
    by_cases h : i < 30
    · have H : ∀ r : Fin 30, lowI true r ≤ highI true r := by decide
      exact H ⟨i, h⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
      have E : (window n).mex ≤ (stepResult n).diag :=
        (local_laws _ _ (letter_allowed n)).2.2.2.2.1
      have hm : -4 ≤ (window n).mex := (mex_range (state n)).1
      have hd := diag_eq n
      unfold diagI at hd
      omega

private theorem prev_low (n : ℕ) : lowI false (29 + n) = pastA n := by
  cases n with
  | zero => decide
  | succ k => simp [show 29 + (k + 1) = 30 + k by omega, lowI, lowerS]

-- A forbidden diagonal is identified against the complete zero family, not just the scanned
-- upper window: strict increase limits the candidate to the preceding, current or next row.
private theorem forbidden (n d : ℕ) : lowI true (30 + n) = lowI false d ↔
    ban (letter n) = some ((d : ℤ) - (30 + (n : ℤ))) := by
  obtain ⟨hl, hr, hk, _⟩ := bracket n
  let a := pastA (n + 1)
  have p : lowI false (29 + n) = a - stride (letter n) := by rw [prev_low]; simp [a, pastA]
  have m : lowI false (30 + n) = a := by simp [a, lowI, lowerS]
  have q : lowI false (31 + n) = a + stride (letter (n + 1)) := by
    rw [show 31 + n = 30 + (n + 1) by omega]; simp [a, lowI, lowerS, pastA]
  have x : lowI true (30 + n) = a + offset (letter n) := by simp [lowI, lowerS, a]
  have hs := stride_cases (letter n)
  have ht := stride_cases (letter (n + 1))
  rw [x, hk]
  by_cases eq₁ : d = 29 + n
  · subst d; rw [p]; split_ifs <;> simp_all <;> omega
  by_cases eq₂ : d = 30 + n
  · subst d; rw [m]; split_ifs <;> simp_all ; omega
  by_cases eq₃ : d = 31 + n
  · subst d; rw [q]; split_ifs <;> simp_all <;> omega
  have hx : a + offset (letter n) ≠ lowI false d := by
    rcases lt_or_ge d (29 + n) with lo | hi
    · have := low_mono false lo; omega
    · have := low_mono false (by omega : 31 + n < d); omega
  simp only [hx, false_iff]
  split_ifs <;> simp <;> omega

private theorem no_overlap (i j : ℕ) (h : lowI true i = lowI false j) : diagI i ≠ j := by
  by_cases hi : i < 30
  · have hlim : ∀ r : Fin 30, lowI true r < lowI false 30 := by decide
    have hj : j < 30 := by
      by_contra! hn
      have := (low_mono false).monotone hn
      have hli : lowI true i < lowI false 30 := hlim ⟨i, hi⟩
      omega
    have H : ∀ r t : Fin 30, lowI true r = lowI false t → diagI r ≠ t.val := by decide
    exact H ⟨i, hi⟩ ⟨j, hj⟩ h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    have he := (forbidden n j).mp h
    have hne : ban (letter n) ≠ some (stepResult n).diag :=
      (local_laws _ _ (letter_allowed n)).2.2.2.2.2.2.2.1
    rw [diag_eq]; intro eq
    exact hne (he.trans (congrArg some (by omega)))

private theorem old_high_check : ∀ (s : State) (c : Letter), allowed (node s).input c = true →
    ∀ (b : Bool), ∀ v ∈ highs (node (dest s c)).w b,
      v = (if b then (result s c).upper else 0) ∨ v + (stride c + 1) ∈ highs (node s).w b := by
  decide

private theorem prior_high (n : ℕ) (b : Bool) (z : ℤ) (hz : z ∈ highs (window n) b) :
    ∃ j < 30 + n, highI b j = cut n + 6 + z := by
  induction n generalizing z with
  | zero =>
    have H : ∀ (b : Bool), ∀ z ∈ highs (window 0) b, ∃ j : Fin 30, highI b j = 75 + z := by decide
    obtain ⟨j, he⟩ := H b z hz
    exact ⟨j, j.isLt, he⟩
  | succ n ih =>
    rcases old_high_check (state n) (letter n) (letter_allowed n) b z hz with eq | old
    · refine ⟨30 + n, by omega, ?_⟩; simp [highI, newUpper, stepResult, eq]
    · obtain ⟨j, hj, he⟩ := ih _ old
      refine ⟨j, by omega, ?_⟩
      simp only [cut, gap]; omega

private theorem one_greedy (i d : ℕ) (hd : (d : ℤ) < diagI i) :
    (∃ j < i, diagI j = d) ∨ (∃ j < i, highI true j = lowI true i + d) ∨
      lowI true i = lowI false d := by
  by_cases hi : i < 30
  · have H : ∀ r : Fin 30, ∀ k : Fin (diagI r).toNat,
        (∃ j : Fin r.val, diagI j = k.val) ∨ (∃ j : Fin r.val, highI true j = lowI true r + k.val) ∨
          lowI true r = lowI false k.val := by decide
    have hlt : d < (diagI i).toNat := by omega
    rcases H ⟨i, hi⟩ ⟨d, hlt⟩ with ⟨j, hj⟩ | ⟨j, hj⟩ | he
    · exact Or.inl ⟨j, j.isLt, hj⟩
    · exact Or.inr (Or.inl ⟨j, j.isLt, hj⟩)
    · exact Or.inr (Or.inr he)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    let r : ℤ := 30 + n
    let k : ℤ := d - r
    let w := window n
    let e := offset (letter n)
    let g := gap n
    have hd' : k < (stepResult n).diag := by rw [diag_eq] at hd; dsimp [k, r]; omega
    have used (h : k < w.mex ∨ k ∈ w.tail) : ∃ j < 30 + n, diagI j = d := by
      have hD := full_diags n (d : ℤ)
      rw [diags_by_rank] at hD
      have pos : 0 < (seg diagI 0 (30 + n)).count (d : ℤ) := by
        rcases h with h | h
        · have hlt : (d : ℤ) < 30 + (n : ℤ) + (window n).mex := by dsimp [k, r, w] at h; omega
          simp [hlt] at hD; omega
        · have hp := List.count_pos_iff.mpr h
          change 0 < (window n).tail.count ((d : ℤ) - (30 + (n : ℤ))) at hp
          omega
      obtain ⟨j, _, hj, he⟩ := (mem_seg ..).mp (List.count_pos_iff.mp pos)
      exact ⟨j, by omega, he⟩
    by_cases hm : k < w.mex
    · exact Or.inl (used (.inl hm))
    · have hs : k ∈ span w.mex ((stepResult n).diag - w.mex).toNat := by
        apply List.count_pos_iff.mp
        rw [count_span]
        have hgood : w.mex ≤ k ∧ k < w.mex + (((stepResult n).diag - w.mex).toNat : ℤ) := by omega
        split <;> omega
      have hG := (local_laws (state n) (letter n) (letter_allowed n)).2.2.2.2.2.2.2.2 k hs
      rcases hG with h | h | h
      · exact Or.inl (used (.inr h))
      · obtain ⟨j, hj, he⟩ := prior_high n true (g + e + k) h
        refine Or.inr (Or.inl ⟨j, hj, ?_⟩)
        simp only [cut_eq, g, e, k, r, gap] at he
        simp [lowI, lowerS, pastA]; omega
      · exact Or.inr (Or.inr ((forbidden n d).mpr h))

private def onRow (l u : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ i, (x = l i ∧ y = u i) ∨ (x = u i ∧ y = l i)

private def queen (x y a b : ℕ) : Prop :=
  (a < x ∧ b = y) ∨ (a = x ∧ b < y) ∨ (a < x ∧ a + y = x + b)

private theorem onRow_swap (l u : ℕ → ℕ) (x y : ℕ) : onRow l u x y ↔ onRow l u y x := by
  unfold onRow
  exact exists_congr fun _ => by tauto

private theorem queen_swap (x y a b : ℕ) : queen x y a b ↔ queen y x b a := by
  unfold queen; omega

private structure RowRules (l u : ℕ → ℕ) (except : ℕ → ℕ → Prop) : Prop where
  ordered : ∀ i, l i ≤ u i
  increasing : StrictMono l
  cover : ∀ x, ∃ i, x = l i ∨ x = u i
  unique : ∀ i j z, (z = l i ∨ z = u i) → (z = l j ∨ z = u j) → i = j
  diagonal : ∀ i j, u i - l i = u j - l j → i = j
  smaller : ∀ i d, d < u i - l i → (∃ j < i, u j - l j = d) ∨
    (∃ j < i, u j = l i + d) ∨ except (l i) (l i + d)

private theorem stable {l u except} (h : RowRules l u except) {x y a b : ℕ}
    (hi : onRow l u x y) (hj : onRow l u a b) : ¬ queen x y a b := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  have oi := h.ordered i
  have oj := h.ordered j
  intro hm
  have eq : i = j := by
    rcases hm with ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨_, hd⟩
    · apply h.unique i j y <;> grind
    · apply h.unique i j x <;> grind
    · apply h.diagonal
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  subst j
  unfold queen at hm
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem absorb_ordered {l u except} (h : RowRules l u except) {x y : ℕ} (hxy : x ≤ y)
    (ho : ¬ onRow l u x y) (he : ¬ except x y) : ∃ a b, queen x y a b ∧ onRow l u a b := by
  obtain ⟨i, rfl | rfl⟩ := h.cover x
  · have hne : y ≠ u i := fun e => ho ⟨i, Or.inl ⟨rfl, e⟩⟩
    by_cases hlt : u i < y
    · exact ⟨l i, u i, Or.inr (Or.inl ⟨rfl, hlt⟩), i, Or.inl ⟨rfl, rfl⟩⟩
    · have hy : l i + (y - l i) = y := by omega
      rcases h.smaller i (y - l i) (by omega) with ⟨j, hji, hd⟩ | ⟨j, hji, hv⟩ | ex
      · have oj := h.ordered j
        exact ⟨l j, u j, Or.inr (Or.inr ⟨h.increasing hji, by omega⟩), j, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨l j, u j, Or.inl ⟨h.increasing hji, hv.trans hy⟩, j, Or.inl ⟨rfl, rfl⟩⟩
      · exact (he (hy ▸ ex)).elim
  · have oi := h.ordered i
    have hn : y ≠ l i := fun e => ho ⟨i, Or.inr ⟨rfl, e⟩⟩
    exact ⟨u i, l i, Or.inr (Or.inl ⟨rfl, by omega⟩), i, Or.inr ⟨rfl, rfl⟩⟩

private theorem absorb {l u except} (h : RowRules l u except)
    (sym : ∀ x y, except x y ↔ except y x) {x y : ℕ} (ho : ¬ onRow l u x y)
    (he : ¬ except x y) : ∃ a b, queen x y a b ∧ onRow l u a b := by
  rcases le_total x y with hxy | hyx
  · exact absorb_ordered h hxy ho he
  · obtain ⟨a, b, hm, hl⟩ := absorb_ordered h hyx (ho ∘ (onRow_swap ..).mpr) (he ∘ (sym x y).mpr)
    exact ⟨b, a, (queen_swap ..).mp hm, (onRow_swap ..).mp hl⟩

private noncomputable abbrev G (x y : ℕ) := wythoffPassGrundy x y false
private def missing (x y k : ℕ) : Prop := ∀ a b, queen x y a b → G a b ≠ k

private theorem mex_iff (x y k : ℕ) : G x y = k ↔ missing x y k ∧ ∀ j < k, ¬missing x y j := by
  classical
  have hn : {m : ℕ | missing x y m}.Nonempty := by
    let V := ((Finset.range (x + 1)).product (Finset.range (y + 1))).image fun p => G p.1 p.2
    obtain ⟨m, hm⟩ := V.exists_notMem
    refine ⟨m, fun a b hab hval => hm ?_⟩
    unfold queen at hab
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hval⟩
  have hrec : G x y = sInf {m | missing x y m} := by
    rw [G, wythoffPassGrundy, wythoffExtraMoveGrundy_eq]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃, _⟩ a b (⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, hb⟩)
      · exact h₁ a ha
      · exact h₂ b hb
      · have hs := h₃ (x - a) (by omega) (by omega) (by omega)
        simpa only [show x - (x - a) = a by omega, show y - (x - a) = b by omega] using hs
    · intro hm
      refine ⟨fun a ha => hm a y (Or.inl ⟨ha, rfl⟩),
        fun b hb => hm x b (Or.inr (.inl ⟨rfl, hb⟩)), ?_, fun h => Bool.noConfusion h⟩
      intro t ht hx hy
      exact hm _ _ (.inr (.inr ⟨by omega, by omega⟩))
  rw [hrec, Nat.sInf_def hn]
  exact Nat.find_eq_iff (p := missing x y) hn

private theorem labels {l₀ u₀ l₁ u₁ : ℕ → ℕ} (z : RowRules l₀ u₀ (fun _ _ => False))
    (o : RowRules l₁ u₁ (onRow l₀ u₀)) (disj : ∀ x y, onRow l₁ u₁ x y → ¬ onRow l₀ u₀ x y)
    (x y : ℕ) : (G x y = 0 ↔ onRow l₀ u₀ x y) ∧ (G x y = 1 ↔ onRow l₁ u₁ x y) := by
  classical
  have ih (a b : ℕ) (hm : queen x y a b) := labels z o disj a b
  have miss (k : ℕ) (L U : ℕ → ℕ) (h : ∀ a b, queen x y a b → (G a b = k ↔ onRow L U a b)) :
      missing x y k ↔ ∀ a b, queen x y a b → ¬onRow L U a b := by
    unfold missing; exact forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun hm => not_congr (h a b hm)
  have hz := miss 0 l₀ u₀ (fun a b hm => (ih a b hm).1)
  have ho := miss 1 l₁ u₁ (fun a b hm => (ih a b hm).2)
  have z0 : G x y = 0 ↔ missing x y 0 := by simp [mex_iff]
  have z1 : G x y = 0 ↔ onRow l₀ u₀ x y := by
    rw [z0, hz]
    constructor
    · intro hn; by_contra h
      obtain ⟨a, b, hm, hr⟩ := absorb z (by simp) h (by simp)
      exact hn a b hm hr
    · exact fun hp a b hm hq => stable z hp hq hm
  refine ⟨z1, ?_⟩
  rw [mex_iff, ho]
  constructor
  · rintro ⟨hn, hzero⟩
    by_contra h
    have nz : ¬ onRow l₀ u₀ x y := fun hp => hzero 0 (by decide) (z0.mp (z1.mpr hp))
    obtain ⟨a, b, hm, hr⟩ := absorb o (onRow_swap l₀ u₀) h nz
    exact hn a b hm hr
  · intro hp
    refine ⟨fun a b hm hq => stable o hp hq hm, fun j hj hmiss => ?_⟩
    have : j = 0 := by omega
    subst j
    exact disj x y hp (z1.mp (z0.mpr hmiss))
termination_by x + y
decreasing_by unfold queen at hm; omega

private def lower (b : Bool) (i : ℕ) := (lowI b i).toNat
private def upper (b : Bool) (i : ℕ) := (highI b i).toNat

private theorem lower_cast (b : Bool) (i : ℕ) : (lower b i : ℤ) = lowI b i :=
  Int.toNat_of_nonneg (low_nn b i)
private theorem upper_cast (b : Bool) (i : ℕ) : (upper b i : ℤ) = highI b i :=
  Int.toNat_of_nonneg (le_trans (low_nn b i) (row_order b i))

private theorem nat_order (b : Bool) (i : ℕ) : lower b i ≤ upper b i := by
  exact_mod_cast (show (lower b i : ℤ) ≤ (upper b i : ℤ) by
    rw [lower_cast, upper_cast]; exact row_order b i)

private theorem zero_upper (i : ℕ) : upper false i = lower false i + i := by
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_add, lower_cast, upper_cast] using zero_diag i

private theorem one_difference (i : ℕ) : ((upper true i - lower true i : ℕ) : ℤ) = diagI i := by
  rw [Nat.cast_sub (nat_order true i), upper_cast, lower_cast]; rfl

private theorem diag_inj (i j : ℕ) (he : diagI i = diagI j) : i = j := by
  by_contra hn
  have nn : 0 ≤ diagI i := sub_nonneg.mpr (row_order true i)
  obtain ⟨n, hN, hh⟩ := diag_settled (diagI i) nn (i + j)
  have ht := two_hits diagI (n := 30 + n) (by omega) (by omega) hn he
  omega

private theorem rules (b : Bool) : RowRules (lower b) (upper b)
    (if b then onRow (lower false) (upper false) else fun _ _ => False) := by
  refine ⟨nat_order b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have H := low_mono b hij
    rw [← lower_cast b i, ← lower_cast b j] at H
    exact_mod_cast H
  · intro x
    obtain ⟨i, h | h⟩ := coord_cover b (x : ℤ) (by omega)
    · exact ⟨i, Or.inl (Int.ofNat_inj.mp (h.trans (lower_cast b i).symm))⟩
    · exact ⟨i, Or.inr (Int.ofNat_inj.mp (h.trans (upper_cast b i).symm))⟩
  · intro i j z hi hj
    apply coord_inj b (z : ℤ) (by omega) i j
    all_goals simp only [← lower_cast, ← upper_cast, Nat.cast_inj]; assumption
  · intro i j he
    cases b with
    | false => simpa [zero_upper] using he
    | true => apply diag_inj; simpa only [← one_difference, Nat.cast_inj] using he
  · intro i d hd
    cases b with
    | false =>
      have hdi : d < i := by simpa [zero_upper] using hd
      exact Or.inl ⟨d, hdi, by simp [zero_upper]⟩
    | true =>
      have hd' : (d : ℤ) < diagI i := by rw [← one_difference]; exact_mod_cast hd
      rcases one_greedy i d hd' with ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | he
      · refine Or.inl ⟨j, hj, Int.ofNat_inj.mp ?_⟩; rwa [one_difference]
      · refine Or.inr (Or.inl ⟨j, hj, Int.ofNat_inj.mp ?_⟩)
        simpa only [upper_cast, Nat.cast_add, lower_cast] using he
      · have eq : lower true i = lower false d := by
          apply Int.ofNat_inj.mp; simpa only [lower_cast] using he
        exact Or.inr (Or.inr ⟨d, Or.inl ⟨eq, by rw [eq, zero_upper]⟩⟩)

private theorem distinct_rows (x y : ℕ) (h₁ : onRow (lower true) (upper true) x y) :
    ¬onRow (lower false) (upper false) x y := by
  obtain ⟨i, hi⟩ := h₁
  rintro ⟨j, hj⟩
  have oi := nat_order true i
  have oj := nat_order false j
  have eq₁ : lower true i = lower false j := by
    rcases hi with h | h <;> rcases hj with k | k <;> omega
  have eq₂ : upper true i = upper false j := by
    rcases hi with h | h <;> rcases hj with k | k <;> omega
  have e : lowI true i = lowI false j := by simp only [← lower_cast, eq₁]
  apply no_overlap i j e
  rw [← one_difference, eq₂, eq₁, zero_upper, Nat.add_sub_cancel_left]

private theorem rank_distance (i : ℕ) :
    (lowI true i - lowI false i) ^ 2 + (highI true i - highI false i) ^ 2 ≤ 17 := by
  by_cases hi : i < 30
  · simpa [lowI, highI, hi, seedLow, seedHigh] using (seed_rows_correct ⟨i, hi⟩).2.2
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 30 ≤ i)
    have h := (edgeFacts (state n) (letter n) (letter_allowed n)).dist
    simpa [lowI, highI, lowerS, newUpper, stepResult, pow_two] using h

end WythoffRank

open WythoffRank in
/-- **Grundy-one positions of Wythoff's game lie near P-positions.** Let
$\mathcal{G}_1(x, y, 0)$ be the Grundy number of the position $(x, y, 0)$ of Wythoff's game with
a pass, in which the pass has been used; this is the Grundy number of $(x, y)$ in classical
Wythoff's game. If $\mathcal{G}_1(x, y, 0) = 1$, then there are $v, w \in \mathbb{N}$ with
$\mathcal{G}_1(v, w, 0) = 0$ and $(x - v)^2 + (y - w)^2 \le 20$: every position with Grundy
number $1$ lies within Euclidean distance $\sqrt{20}$ of a P-position.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Corollary 1 (`integers-2025-G4-cor-1`). -/
public theorem wythoffGrundy_one_near_zero (x y : ℕ)
    (h : wythoffPassGrundy x y false = 1) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  have H := labels (rules false) (rules true) distinct_rows x y
  obtain ⟨i, hi⟩ := H.2.mp h
  have near := rank_distance i
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨lower false i, upper false i, ?_, ?_⟩
    · exact (labels (rules false) (rules true) distinct_rows _ _).1.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · rw [lower_cast, lower_cast, upper_cast, upper_cast]; omega
  · refine ⟨upper false i, lower false i, ?_, ?_⟩
    · exact (labels (rules false) (rules true) distinct_rows _ _).1.mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · rw [upper_cast, upper_cast, lower_cast, lower_cast]; omega

end MetaMathlibExt
