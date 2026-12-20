/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords

/-!
# Relative positions of the Thue–Morse word

Among binary words beginning with `a` and containing both letters infinitely often, only the
Thue–Morse word agrees, under the encoding `a ↦ 1`, `b ↦ -1`, with its relative position sequence.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 70 (p. 34).
  The proof uses the two-letter blocks of Proposition 69 (p. 34).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

/-- **Characterization of the Thue–Morse word by its relative positions.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that starts with $a$ and in
which both letters occur infinitely often, and let $r$ be its relative position function. Then
$r(n) = 1$ when $\ell_{n-1} = a$ and $r(n) = -1$ when $\ell_{n-1} = b$, for all $n \ge 1$, if and
only if $w$ is the Thue–Morse word $t = abbabaab\cdots$ (the Thue–Morse sequence with $0$ read as
$a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 70
(`jis-2025-25.1.5-thm-70`). -/
public theorem relativePosition_self_coding_iff_thueMorse {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then 1 else -1) ↔ w = (fun i => !thueMorse i)
    := by
  constructor
  · intro h
    have hd := dimers_of_unit_relativePosition hw fun k => by
      rw [h (k + 1) (by omega)]
      split <;> simp
    have even (i : ℕ) : w (2 * i) = w i := by
      have hs := (relativePosition_of_dimers hd (i + 1) (by omega)).symm.trans
        (h (i + 1) (by omega))
      rw [Nat.add_sub_cancel] at hs
      cases he : w (2 * i) <;> cases hi : w i <;> simp [he, hi] at hs ⊢
    have odd (i : ℕ) : w (2 * i + 1) = !w i :=
      (Bool.eq_not_iff.mpr (hd i).symm).trans (congrArg Bool.not (even i))
    funext i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i = 0
      · simpa [hi, thueMorse] using h₀
      have hm : w (i / 2) = !thueMorse (i / 2) := ih (i / 2) (by omega)
      obtain he | ho : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
      · rw [he, even, thueMorse_double, hm]
      · rw [ho, odd, thueMorse_double_add_one, hm]
  · rintro rfl n hn
    have hd (i : ℕ) : (!thueMorse (2 * i)) ≠ (!thueMorse (2 * i + 1)) := by
      rw [thueMorse_double, thueMorse_double_add_one]
      cases thueMorse i <;> decide
    simpa only [thueMorse_double] using
      relativePosition_of_dimers (w := fun i => !thueMorse i) hd n hn

end MetaMathlibExt
