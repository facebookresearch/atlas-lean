/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.CompactifiedClosedStringTDuality

/-!
# Tests for compactified closed-string T-duality

Concrete applications of `WantedExt.Physics.compactifiedClosedString_tDuality` at inverse
string tension 4 and radii 2 and 3 exercise oscillator counts, label and spectrum equivalences,
the sharp bound, all four enhanced labels, the self-dual radius, and the tachyon.
`MathlibExtTest.Physics.CompactifiedClosedStringTDuality.Label`,
`MathlibExtTest.Physics.CompactifiedClosedStringTDuality.matched`, and
`MathlibExtTest.Physics.CompactifiedClosedStringTDuality.massSq` specialize the labels and mass.
`MathlibExtTest.Physics.CompactifiedClosedStringTDuality.excitation` constructs nonempty
oscillator-resolved test states.
-/

namespace MathlibExtTest.Physics.CompactifiedClosedStringTDuality

open WantedExt.Physics

private abbrev Label := (ℤ × ℤ) × (ℕ × ℕ)

private def matched (q : Label) : Prop :=
  (q.2.1 : ℤ) - (q.2.2 : ℤ) = q.1.1 * q.1.2

private noncomputable def massSq (r : ℝ) (q : Label) : ℝ :=
  ((q.1.1 : ℝ) / r) ^ 2 + ((q.1.2 : ℝ) * r / 4) ^ 2 +
    (2 / 4) * ((q.2.1 : ℝ) + (q.2.2 : ℝ) - 2)

private noncomputable def excitation (N : ℕ) (i : Fin 24) : closedStringOscillators N :=
  ⟨fun j => ⟨⟨if j = i then N else 0, by split <;> omega⟩,
    Nat.Partition.indiscrete _⟩, by simp⟩

example : Nat.card (closedStringOscillators 1) = 24 ∧
    Nat.card (closedStringOscillators 2) = closedStringOscillatorDegeneracy 2 ∧
    closedStringOscillatorDegeneracy 0 = 1 := by
  obtain ⟨hc, h0, h1, _⟩ := compactifiedClosedString_tDuality 4 3 (by norm_num) (by norm_num)
  exact ⟨(hc 1).trans h1, hc 2, h0⟩

example :
    (fun q : Label => ((q.1.2, q.1.1), q.2)) ((3, 2), (7, 1)) = ((2, 3), (7, 1)) ∧
    (((3, 2), (7, 1)) : Label).2 = (7, 1) ∧ 0 < (4 : ℝ) / 3 ∧
    matched ((3, 2), (7, 1)) ∧
    massSq 3 ((2, 3), (7, 1)) = massSq (4 / 3) ((3, 2), (7, 1)) := by
  obtain ⟨_, _, _, hp, hs, _⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  have h := hs ((2, 3), (7, 1))
  exact ⟨h.1, h.2.1, hp, h.2.2.1.mpr (by norm_num), h.2.2.2.2⟩

example : ∃ e : {q : Label // 0 < (3 : ℝ) ∧ matched q} ≃
    {q : Label // 0 < (4 : ℝ) / 3 ∧ matched q},
    (e ⟨((2, 3), (7, 1)), by norm_num [matched]⟩).val = ((3, 2), (7, 1)) := by
  obtain ⟨_, _, _, _, _, ⟨e, he⟩, _⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  exact ⟨e, he ⟨((2, 3), (7, 1)), by norm_num⟩⟩

example :
    let S := fun r : ℝ =>
      {s : (ℤ × ℤ) × (closedStringOscillators 7 × closedStringOscillators 1) //
        matched (s.1, (7, 1)) ∧ massSq r (s.1, (7, 1)) = 1225 / 144}
    ∃ e : S 3 ≃ S (4 / 3), ∃ s : S 3,
      s.val.1 = (2, 3) ∧ (e s).val.1 = (3, 2) ∧ (e s).val.2 = s.val.2 := by
  obtain ⟨_, _, _, _, _, _, hs, _⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  obtain ⟨e, he⟩ := hs 7 1 (1225 / 144)
  let s : {s : (ℤ × ℤ) × (closedStringOscillators 7 × closedStringOscillators 1) //
      matched (s.1, (7, 1)) ∧ massSq 3 (s.1, (7, 1)) = 1225 / 144} :=
    ⟨((2, 3), (excitation 7 0, excitation 1 1)), by norm_num [matched, massSq]⟩
  exact ⟨e, s, rfl, (he s).1, (he s).2⟩

example : (2 * |((-2 * 3 : ℤ) : ℝ)| / 4 ≤
    ((-2 : ℝ) / 3) ^ 2 + ((3 : ℝ) * 3 / 4) ^ 2) ∧
    (((-2 : ℝ) / 3) ^ 2 + ((3 : ℝ) * 3 / 4) ^ 2 ≠
      2 * |((-2 * 3 : ℤ) : ℝ)| / 4) := by
  obtain ⟨_, _, _, _, _, _, _, hb, _⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] using (hb (-2) 3).1
  · intro h
    have h := (hb (-2) 3).2.mp (by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] using h)
    norm_num at h

example : ((-1 : ℝ) / 2) ^ 2 + ((-1 : ℝ) * 2 / 4) ^ 2 =
    2 * |((-1 * -1 : ℤ) : ℝ)| / 4 := by
  obtain ⟨_, _, _, _, _, _, _, hb, _⟩ := compactifiedClosedString_tDuality 4 2
    (by norm_num) (by norm_num)
  simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] using
    ((hb (-1) (-1)).2).mpr (by norm_num)

example : ∀ q : Label,
    q = ((1, 1), (1, 0)) ∨ q = ((-1, -1), (1, 0)) ∨
    q = ((1, -1), (0, 1)) ∨ q = ((-1, 1), (0, 1)) →
    matched q ∧ massSq 2 q = 0 ∧
      closedStringOscillatorDegeneracy q.2.1 * closedStringOscillatorDegeneracy q.2.2 = 24 ∧
      Nat.card {s : closedStringOscillators q.2.1 × closedStringOscillators q.2.2 //
        (closedStringVectorOscillator q.2.1 s.1 ∧ q.2.2 = 0) ∨
        (q.2.1 = 0 ∧ closedStringVectorOscillator q.2.2 s.2)} = 23 := by
  obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := compactifiedClosedString_tDuality 4 2
    (by norm_num) (by norm_num)
  intro q hq
  obtain ⟨hm, hmass, hd, hv, _⟩ := he q hq
  have hz : massSq 2 q = 0 := hmass.trans (by norm_num)
  exact ⟨hm, hz, hd, hv⟩

example : ∀ q : Label,
    q = ((1, 1), (1, 0)) ∨ q = ((-1, -1), (1, 0)) ∨
    q = ((1, -1), (0, 1)) ∨ q = ((-1, 1), (0, 1)) →
    massSq 3 q = 25 / 144 ∧ massSq 3 q ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  intro q hq
  have hm : massSq 3 q = 25 / 144 := (he q hq).2.1.trans (by norm_num)
  refine ⟨hm, ?_⟩
  rw [hm]
  norm_num

example : (4 : ℝ) / 2 = 2 ∧ (4 : ℝ) / 3 ≠ 3 ∧
    massSq 3 ((0, 0), (0, 0)) = -1 ∧ massSq (4 / 3) ((0, 0), (0, 0)) = -1 ∧
    closedStringOscillatorDegeneracy 0 * closedStringOscillatorDegeneracy 0 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, ht⟩ := compactifiedClosedString_tDuality 4 3
    (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, hf2, _⟩ := compactifiedClosedString_tDuality 4 2
    (by norm_num) (by norm_num)
  have hs : (2 : ℝ) = Real.sqrt 4 := by
    symm
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨hf2.mpr hs, fun h => ?_, ?_, ?_, ht.2.1⟩
  · have h := hf.mp h
    rw [← hs] at h
    norm_num at h
  · exact ht.2.2.1.trans (by norm_num)
  · exact ht.2.2.2.trans (by norm_num)

end MathlibExtTest.Physics.CompactifiedClosedStringTDuality
