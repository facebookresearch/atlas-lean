/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.Fourier.ProjectedThreeQuery

open Finset BooleanAnalysis.ProjectedTest

private def copyMap : Fin 3 → Fin 2 := ![0, 0, 1]
private def triple (x : Fin 3 → Bool) := (x 0 == x 1) == x 2
private def pairSign (x : Fin 3 → Bool) := x 0 == x 1
private def good (y : Fin 2 → Bool) := y 1
private def unrelated (y : Fin 2 → Bool) := y 0

#guard parityImage copyMap {0, 1} = ∅
#guard parityImage copyMap univ = {1}
#guard coefficient ℚ triple univ = 1 && coefficient ℚ triple ∅ = 0
#guard acceptance (1/4 : ℚ) copyMap triple good = 9 / 16
#guard acceptance (1/4 : ℚ) copyMap triple unrelated = 1 / 2
#guard acceptance (1/4 : ℚ) copyMap pairSign (fun _ ↦ true) = 5 / 8
#guard acceptance (0 : ℚ) copyMap triple good = 1
#guard acceptance (1 : ℚ) copyMap triple good = 0
#guard acceptance (1/2 : ℚ) copyMap (fun _ ↦ true) (fun _ ↦ true) = 1

-- A separate enumeration applies physical flips to the copied product. Each coordinate's
-- four equally likely choices give one flip and three keeps. There are 32·64 trials.
private def trial (u : Fin 3 → Bool) (y : Fin 2 → Bool) (coin : Fin 3 → Fin 4) :=
  let v := fun i ↦ (u i == y (copyMap i)) != (coin i == 0)
  passes triple good u y v
#guard (∑ u : Fin 3 → Bool, ∑ y : Fin 2 → Bool,
  (univ.filter (fun c : Fin 3 → Fin 4 ↦ trial u y c)).card) = 1152

example (ρ : ℝ) : 2 * acceptance ρ copyMap triple good - 1 =
    ∑ S : Finset (Fin 3), (1 - 2 * ρ) ^ S.card * (coefficient ℝ triple S) ^ 2 *
      coefficient ℝ good (parityImage copyMap S) := bias_eq ρ copyMap triple good

example {δ : ℚ} (hr : 1 / 2 + δ ≤ acceptance (1/4 : ℚ) copyMap triple good) :
    2 * δ ≤ ∑ S ∈ (univ : Finset (Finset (Fin 3))).erase ∅,
      (1 - 2 * (1/4 : ℚ)) ^ S.card * (coefficient ℚ triple S) ^ 2 *
        coefficient ℚ good (parityImage copyMap S) :=
  folded_bound _ _ copyMap triple good (by decide) hr

-- Source positions 0 and 1 have the same projected coordinate. The test sees only the flip
-- at position 1 for this matching pair, not a flip at its colliding neighbor.
private def sourceLC (u : Fin 3 → Bool) := u 1
private def targetLC (y : Fin 2 → Bool) := y 0
private def probe (z : Fin 3 → Bool) :=
  let u : Fin 3 → Bool := ![false,true,true]
  let y : Fin 2 → Bool := ![false,true]
  passes sourceLC targetLC u y (fun i ↦ (u i == y (copyMap i)) != z i)

#guard probe ![true,false,true] && !(probe ![false,true,false])
#guard acceptance (1/4 : ℚ) copyMap sourceLC targetLC = 3/4
#guard acceptance (2/5 : ℚ) copyMap sourceLC targetLC = 3/5
#guard acceptance (2/5 : ℚ) copyMap sourceLC good = 1/2
#guard acceptance (0 : ℚ) copyMap sourceLC targetLC = 1 &&
  acceptance (1 : ℚ) copyMap sourceLC targetLC = 0

-- Enumerate actual flip choices at rate 1/4 independently on all three source coordinates.
#guard (∑ u : Fin 3 → Bool, ∑ y : Fin 2 → Bool, (univ.filter (fun c : Fin 3 → Fin 4 ↦
  passes sourceLC targetLC u y (fun i ↦ (u i == y (copyMap i)) != (c i == 0)))).card) = 1536

example (ρ : ℝ) : acceptance ρ copyMap sourceLC targetLC = 1 - ρ :=
  (fourier_expansion_and_completeness ρ copyMap).2 1

example (ρ : ℚ) : acceptance ρ copyMap triple good = 1 / 2 + (1 / 2) *
    ∑ S : Finset (Fin 3), (1 - 2 * ρ) ^ S.card * (coefficient ℚ triple S) ^ 2 *
      coefficient ℚ good (parityImage copyMap S) :=
  (fourier_expansion_and_completeness ρ copyMap).1 good triple

-- A constant map need not hit every target label, either. Only the matching label matters.
#guard acceptance (1/3 : ℚ) (fun _ : Fin 3 ↦ (1 : Fin 2)) (fun x ↦ x 0) (fun y ↦ y 1) = 2/3

example {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (π : β → γ) (b : β) (δ : ℝ) : acceptance δ π (· b) (· (π b)) = 1 - δ :=
  (fourier_expansion_and_completeness δ π).2 b
