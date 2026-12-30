/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Control.SaturatedAffineSimulation

/-!
# A binary machine that flips a bit, moves right and halts

On the blank tape the written one moves to the beginning of the left word. The new scanned
symbol is still zero. The test checks the decoded result of the actual planar step as well as
its equality to the successor code; the four-layer map fixes that code thereafter.
-/

namespace SaturatedAffineTest

open SaturatedAffine

private def flipHalt : Machine 2 2 := fun _ s ↦ (if s = 0 then 1 else 0, .right, 0)
local notation "start" => ((fun _ ↦ 0, fun _ ↦ 0, 1) : Configuration 2 2)
local notation "stopped" => ((fun _ ↦ 0, Stream'.cons 1 (fun _ ↦ 0), 0) : Configuration 2 2)

example : step flipHalt start = stopped ∧ (step flipHalt start).2.1 0 = 1 ∧
    (step flipHalt start).1 0 = 0 ∧ (step flipHalt start).2.2 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- **Flip, move right and halt.** The four-layer map sends the code of the blank tape in state
$1$ to the code with left word $100\ldots$, right word $00\ldots$ and state $0$; decoding
recovers that configuration, and a second planar step leaves it fixed. -/
public theorem flip_right_halt : ∃ (g : ℝ × ℝ → ℝ × ℝ) (ν : square → Configuration 2 2)
    (h : g (encode start) ∈ square),
    Network 4 (fun (x : Bool → ℝ) (j : Bool) ↦ if j then (g (x false, x true)).2 else
      (g (x false, x true)).1) ∧
    g (encode start) = encode stopped ∧ ν ⟨g (encode start), h⟩ = stopped ∧
    g (encode stopped) = encode stopped := by
  obtain ⟨g, ν, N, T, hE, hN, _, _, hfour, _, _, _, _, _, _, _, hc⟩ :=
    exists_simulation flipHalt
  have he : g (encode start) = encode stopped := (hc start).2
  have hx : encode stopped ∈ square := hN (hE ⟨stopped, rfl⟩)
  refine ⟨g, ν, he ▸ hx, hfour, he, ?_, (hc stopped).2⟩
  exact (congrArg ν (Subtype.ext he)).trans (hc stopped).1

end SaturatedAffineTest
