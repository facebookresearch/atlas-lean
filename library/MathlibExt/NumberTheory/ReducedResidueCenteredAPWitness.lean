/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReducedResidueLongestAP

/-!
# Progression witnesses in the absolute least reduced residues

A positive length is at most the longest progression length precisely when it is witnessed by
an arithmetic progression in the centered interval whose terms have gcd one with the modulus.
-/

namespace MetaMathlibExt

/-- **Witness criterion for the absolute least reduced residue progression length.** For a modulus
`n` and a positive length `s`, the longest progression has length at least `s` if and only if
some progression of length `s` with positive difference stays in the centered interval and every
term has gcd one with `n`. -/
public theorem le_absLeastAPLength_iff {n s : ℕ} (hs : 0 < s) :
    s ≤ absLeastAPLength n ↔
      ∃ b : ℤ, ∃ d : ℕ, 0 < d ∧ ∀ i : Fin s,
        (-⌈(n : ℚ) / 2⌉ : ℤ) + 1 ≤ b + (i : ℕ) * d ∧
        b + (i : ℕ) * d ≤ -⌈(n : ℚ) / 2⌉ + n ∧ Int.gcd (b + (i : ℕ) * d) n = 1 := by
  unfold absLeastAPLength longestAPLength
  have hb : BddAbove {t : ℕ | ∃ b : ℤ, ∃ d : ℕ, 0 < d ∧
      ∀ i < t, b + i * d ∈ reducedResidueWindow (-⌈(n : ℚ) / 2⌉) n} :=
    ⟨n, fun _ ⟨_, _, hd, h⟩ => apLength_le hd h⟩
  constructor
  · intro h
    have hlt := lt_of_lt_of_le (Nat.sub_one_lt hs.ne') h
    obtain ⟨t, ⟨b, d, hd, hw⟩, ht⟩ := (lt_csSup_iff' hb).mp hlt
    refine ⟨b, d, hd, fun i => ?_⟩
    simpa only [reducedResidueWindow, Finset.mem_filter, Finset.mem_Icc, and_assoc] using
      hw i (i.isLt.trans_le (by omega : s ≤ t))
  · rintro ⟨b, d, hd, h⟩
    refine le_csSup hb ⟨b, d, hd, fun i hi => ?_⟩
    simpa only [reducedResidueWindow, Finset.mem_filter, Finset.mem_Icc, and_assoc] using
      h ⟨i, hi⟩

end MetaMathlibExt
