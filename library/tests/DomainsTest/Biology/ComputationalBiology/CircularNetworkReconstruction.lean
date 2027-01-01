/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.CircularNetworkReconstruction

/-! # Tests of circular split network reconstruction -/

namespace DomainsTest.Biology.ComputationalBiology.CircularNetworkReconstruction

open WantedExt.Biology.CircularNetworkReconstructionWanted

example : encodeOutput (n := 2) [({1, 2}, 4), ({2}, 7)] = [4, 0, 1, 1, 7, 0, 0, 1] := by
  rfl

-- The program emits one fixed-width record per split. Every true split has a positive
-- representative in the decoded rows.
example {n : ℕ} (S : Finset (Finset (Fin (n + 1)))) (w : Finset (Fin (n + 1)) → ℝ)
    (τ R Δ Ω : ℝ) (D : Fin (n + 1) → Fin (n + 1) → ENNReal)
    (hn : IsNetwork S w) (hc : IsCircular S) (he : IsDistorted S w τ R D)
    (hd : chordDepth S w ≤ Δ) (hi : maximumIncompatibility S w ≤ Ω)
    (ht : τ < minimumWeight S w / 4)
    (hr : R > 3 * Δ + 7 * Ω + (5 / 2 : ℝ) * minimumWeight S w) :
    ∃ (m : ℕ) (input output : Fin m) (code : List (Instruction m)) (t : ℕ)
      (rows : List (Finset (Fin (n + 1)) × ℝ)),
      let final := (step code)^[t] ⟨0, Function.update (fun _ => []) input (encodeInput τ Δ Ω D)⟩
      code[final.pc]? = some .halt ∧ final.stack output = encodeOutput rows ∧
      (final.stack output).length = S.card * (n + 2) ∧
      ∀ A ∈ S, ∃ v : ℝ, (A, v) ∈ rows ∧ 0 < v ∧ |v - w A| < 2 * τ := by
  obtain ⟨m, input, output, code, _, _, prog⟩ := circularNetwork_reconstruction
  obtain ⟨t, rows, _, halt, out, hnd, hs, hw⟩ := prog n S w τ R Δ Ω D hn hc he hd hi ht hr
  refine ⟨m, input, output, code, t, rows, halt, out, ?_, ?_⟩
  · have width (l : List (Finset (Fin (n + 1)) × ℝ)) :
        (encodeOutput l).length = l.length * (n + 2) := by
      unfold encodeOutput
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons,
          List.length_ofFn, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [out, width, ← hs, List.toFinset_card_of_nodup hnd, List.length_map]
  intro A hA
  rw [← hs, List.mem_toFinset, List.mem_map] at hA
  obtain ⟨⟨B, v⟩, hv, rfl⟩ := hA
  exact ⟨v, hv, hw _ hv⟩

end DomainsTest.Biology.ComputationalBiology.CircularNetworkReconstruction
