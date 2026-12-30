/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import Mathlib.Tactic

/-!
# Strings for exact packing into bins of four items
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

structure Data where
  p : ℕ
  target : ℕ
  items : List ℕ

structure Valid (d : Data) : Prop where
  pos : 0 < d.p
  count : d.items.length = 4 * d.p
  total : d.items.sum = d.p * d.target

namespace Data

variable (d : Data)

def bins := 2 * d.p + 1

def half := 4 * d.p - 1

def visits := d.items.length * (2 * d.half)

def pad := 12 * (d.visits + 2)

def scale := 2 * d.pad

def unit := d.target + 1

def budget := d.target + 4 * d.unit

def weight (a : ℕ) := d.scale * (a + d.unit)

def core := 2 * (d.scale * d.budget + d.scale + 10)

def room (b : ℕ) := if b % 2 = 1 then d.scale * d.budget else 0

def roof (b : ℕ) := d.core + d.room b + d.pad + 2

def jump := d.core + d.scale * d.budget + d.pad + 2

def frame := ((List.range d.bins).reverse.flatMap fun b => [2, d.roof b]) ++ [2]

def tour (a : ℕ) := List.replicate (2 * d.p - 1) 0 ++ [d.weight a] ++
  List.replicate (6 * d.p - 2) 0

def waves := d.items.flatMap d.tour

def width := 2 + d.frame.length + 2 * d.waves.length + d.waves.sum + d.bins * d.core

def bridge (t : ℕ) := 2 * (t + 1) * d.width

def layer (a t : ℕ) := [d.bridge t] ++ List.replicate a 2 ++ [d.jump]

def centre (b : ℕ) := [d.bridge (d.waves.length + b)] ++ List.replicate (d.core - 1) 2

def payload := (d.waves.zipIdx.flatMap fun x => d.layer x.1 x.2) ++
  (List.range d.bins).flatMap d.centre

def cap := [true, false, false] ++ List.replicate (d.width - 2) true ++ [false, false, true]

def body (ns : List ℕ) := ns.flatMap fun n => List.replicate n false ++ List.replicate d.width true

def chain := [false] ++ d.cap ++ d.body d.frame ++ [false, false] ++ d.cap ++
  d.body d.payload ++ [false]

def problem : HPFoldingInstance := (d.chain, d.width * (d.width - 1) + 4)

end Data

structure Placement (d : Data) where
  wall : ℕ → ℕ
  row : ℕ → ℕ
  top : wall 0 = d.width - 1
  bottom : wall (d.frame.length + 1) = 0
  bound : ∀ k, k ≤ d.frame.length + 1 → wall k < d.width
  step : ∀ k, k ≤ d.frame.length →
    ((wall k : ℤ) - wall (k + 1)).natAbs + 1 ≤ d.frame.getD k 2
  inside : ∀ i, i < d.payload.length → 0 < row i ∧ row i < d.width - 1
  apart : ∀ i, i < d.payload.length → ∀ k, k ≤ d.frame.length + 1 → row i ≠ wall k
  distinct : Set.InjOn row (Set.Iio d.payload.length)
  consecutive : ∀ i, i + 1 < d.payload.length → d.payload.getD (i + 1) 0 = 2 →
    ((row i : ℤ) - row (i + 1)).natAbs = 1

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
