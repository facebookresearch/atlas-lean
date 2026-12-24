/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Streaming.MisraGriesFrequencyEstimates

/-! # Boundary cases for the Misra–Gries frequency estimates -/

open Cslib.Algorithms.Lean.MisraGries
open MathlibExt.Probability.Streaming.AMS (freq)

-- With one counter slot and a length cap of three, four bits suffice for a binary alphabet.
example : ∃ (init : Fin 16) (update : Fin 16 → Fin 2 → Fin 16) (decode : Fin 16 → List (Fin 2 × ℕ)),
    ∀ s : List (Fin 2), s.length ≤ 3 → decode (s.foldl update init) = (run 2 s).1 := by
  obtain ⟨init, update, decode, h⟩ := frequency_estimates 2 3 2 (by decide)
  exact ⟨init, update, decode, fun s hs => (h s hs).1⟩

-- A nonintegral threshold: the surviving key lost one occurrence, but is still frequent.
example : let s : List (Fin 2) := [0, 1, 0]
    counter (run 2 s).1 0 = 1 ∧ freq s 0 = 2 ∧ 0 ∈ frequentItems 2 s ∧ 1 ∉ frequentItems 2 s := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  unfold freq
  exact_mod_cast (show ([0, 1, 0] : List (Fin 2)).count 0 = 2 by decide)
