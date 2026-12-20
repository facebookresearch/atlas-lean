/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RelativePositionInjective

/-!
# Reflection of binary words

Complementing every bit swaps the two first-letter classes of binary words in which both letters
occur infinitely often. For two such words, one is the reflection of the other exactly when their
relative positions are negatives of each other at every positive occurrence number.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 11 (p. 8).
  The converse uses Lemma 5 (pp. 5–6) via `eq_iff_relativePosition_eq`.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=8
-/

namespace MetaMathlibExt

/-- **Reflection of binary words and relative position.** Let $\mathcal{W}$ be the set of
infinite words over $\{a, b\}$ in which both letters occur infinitely often, and let
$a\mathcal{W}$ and $b\mathcal{W}$ be its words that begin with $a$ and with $b$. For a word $w$
let $\bar w$ be its reflection, obtained by exchanging $a$ and $b$ at every position, and let
$r_w(n) = p_b(n) - p_a(n)$ be its relative position function, where $p_a(n)$ and $p_b(n)$ are
the positions of the $n$-th $a$ and the $n$-th $b$ in $w$. Then (a) the map $w \mapsto \bar w$
sends $a\mathcal{W}$ onto $b\mathcal{W}$ and $b\mathcal{W}$ onto $a\mathcal{W}$; and (b) for all
$w, w' \in \mathcal{W}$, $\bar w = w'$ if and only if $r_w(n) = -r_{w'}(n)$ for every $n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 11
(`jis-2025-25.1.5-prop-11`). -/
public theorem reflection_image_and_relativePosition :
    ((fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = true} =
        {w | BothLettersInfinite w ∧ w 0 = false}) ∧
      ((fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = false} =
        {w | BothLettersInfinite w ∧ w 0 = true}) ∧
      ∀ w w' : ℕ → Bool, BothLettersInfinite w → BothLettersInfinite w' →
        ((fun i => !w i) = w' ↔ ∀ n, 1 ≤ n → relativePosition w n = -relativePosition w' n) := by
  have swap (w : ℕ → Bool) (α : Bool) : (fun i => (!w i) = α) = (fun i => w i = !α) := by
    funext i
    cases w i <;> cases α <;> simp
  have infinite (w : ℕ → Bool) (hw : BothLettersInfinite w) :
      BothLettersInfinite (fun i => !w i) := by
    refine bothLettersInfinite_iff.mpr fun α => ?_
    rw [swap w α]
    exact bothLettersInfinite_iff.mp hw (!α)
  have image (α : Bool) :
      (fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = α} =
        {w | BothLettersInfinite w ∧ w 0 = !α} := by
    ext v
    constructor
    · rintro ⟨w, ⟨hw, hhead⟩, rfl⟩
      exact ⟨infinite w hw, congrArg Bool.not hhead⟩
    · rintro ⟨hv, hhead⟩
      exact ⟨fun i => !v i, ⟨infinite v hv, by simpa using congrArg Bool.not hhead⟩,
        funext fun i => Bool.not_not (v i)⟩
  have relative (w : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
      relativePosition (fun i => !w i) n = -relativePosition w n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [relativePosition_eq_sub, letterPosition_succ, swap, Bool.not_false, Bool.not_true,
      Int.neg_sub]
  refine ⟨image true, image false, fun w w' hw hw' => ?_⟩
  rw [eq_iff_relativePosition_eq (infinite w hw) hw']
  exact forall_congr' fun n => imp_congr_right fun hn => by
    rw [relative w hn, neg_eq_iff_eq_neg]

end MetaMathlibExt
