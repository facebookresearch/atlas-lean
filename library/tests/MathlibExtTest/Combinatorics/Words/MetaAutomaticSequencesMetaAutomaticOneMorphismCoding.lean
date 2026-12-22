/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticOneMorphismCoding

/-!
# Tests for the uniform morphism coding

The first sixteen letters exercise all four letters and both parity values. The block law
also gives each of the four digit branches at arbitrary indices.
-/

namespace MetaMathlibExt

example : ∃ w : ℕ → ℕ,
    w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 1 ∧ w 3 = 2 ∧
    w 4 = 1 ∧ w 5 = 2 ∧ w 6 = 3 ∧ w 7 = 0 ∧
    w 8 = 1 ∧ w 9 = 2 ∧ w 10 = 3 ∧ w 11 = 0 ∧
    w 12 = 2 ∧ w 13 = 3 ∧ w 14 = 0 ∧ w 15 = 1 ∧
    w 24 = 3 ∧ w 25 = 0 ∧ w 26 = 2 ∧ w 27 = 3 ∧
    (∀ n, metaAutomaticOne n = decide (w n % 2 = 1)) := by
  obtain ⟨w, h0, hblock, hcode⟩ := metaAutomaticOne_morphism_coding
  have h1 := hblock 0 1 (by decide)
  have h2 := hblock 0 2 (by decide)
  have h3 := hblock 0 3 (by decide)
  simp [h0] at h1 h2 h3
  have h4 := hblock 1 0 (by decide)
  have h5 := hblock 1 1 (by decide)
  have h6 := hblock 1 2 (by decide)
  have h7 := hblock 1 3 (by decide)
  have h8 := hblock 2 0 (by decide)
  have h9 := hblock 2 1 (by decide)
  have h10 := hblock 2 2 (by decide)
  have h11 := hblock 2 3 (by decide)
  have h12 := hblock 3 0 (by decide)
  have h13 := hblock 3 1 (by decide)
  have h14 := hblock 3 2 (by decide)
  have h15 := hblock 3 3 (by decide)
  simp [h1, h2, h3] at h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have h24 := hblock 6 0 (by decide)
  have h25 := hblock 6 1 (by decide)
  have h26 := hblock 6 2 (by decide)
  have h27 := hblock 6 3 (by decide)
  simp [h6] at h24 h25 h26 h27
  exact ⟨w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h24, h25, h26, h27, hcode⟩

example : ∃ w : ℕ → ℕ, w 0 = 0 ∧
    (∀ n, (w (4 * n), w (4 * n + 1), w (4 * n + 2), w (4 * n + 3)) =
      (([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD 0 0,
       ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD 1 0,
       ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD 2 0,
       ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD 3 0)) ∧
    (∀ n, metaAutomaticOne n = decide (w n % 2 = 1)) := by
  obtain ⟨w, h0, hblock, hcode⟩ := metaAutomaticOne_morphism_coding
  refine ⟨w, h0, fun n => ?_, hcode⟩
  simpa only [Nat.add_zero] using
    congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p)
      (show (w (4 * n + 0), w (4 * n + 1), w (4 * n + 2), w (4 * n + 3)) = _ by
        rw [hblock n 0 (by decide), hblock n 1 (by decide),
          hblock n 2 (by decide), hblock n 3 (by decide)])

end MetaMathlibExt
