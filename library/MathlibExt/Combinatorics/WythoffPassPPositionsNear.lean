/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass
import MathlibExt.Combinatorics.WythoffGrundyOneNearZero
import MathlibExt.Combinatorics.WythoffPassGrundyOne
import MathlibExt.Combinatorics.WythoffPassPPositionsCorner
import Mathlib.Tactic.NormNum

/-!
# P-positions of Wythoff's game with a pass lie near Wythoff's P-positions

Let `𝒢₁(x, y, p)` be the Grundy numbers of Wythoff's game with a one-time pass
(`MetaMathlibExt.wythoffPassGrundy`), where `p = 1` means that the pass is still available and
`p = 0` gives classical Wythoff's game. Every position `(x, y)` with `𝒢₁(x, y, 1) = 0` lies within
Euclidean distance `√20` of a P-position `(v, w)` of classical Wythoff's game, one with
`𝒢₁(v, w, 0) = 0`.

## Main statements

* `MetaMathlibExt.wythoffPass_pPosition_near_wythoff_pPosition`: the statement above.

## Proof

The source proves its Theorem 5 from its Corollaries 1 and 2. If `x ≥ 9` or `y ≥ 9`, then
`𝒢₁(x, y, 1) = 0` gives `𝒢₁(x, y, 0) = 1` (Corollary 2, p. 11;
`MetaMathlibExt.wythoffPassGrundy_true_eq_zero_iff`), and every position of Grundy number `1` in
classical Wythoff's game lies within squared distance `20` of a P-position (Corollary 1, p. 4;
`MetaMathlibExt.wythoffGrundy_one_near_zero`). Corollary 2 does not cover `x, y ≤ 8`. There the
P-positions with the pass available form the set `B` of the source's Definition 12 (p. 6), by its
Lemma 1 (p. 7; `MetaMathlibExt.wythoffPass_pPositions_le_eight`), and each of the nine pairs of `B`
lies within squared distance `4` of a pair of the set `A` of classical P-positions of that lemma.

## References

* [Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*
  (Theorem 5, p. 11)][miyadera2025wythoffpass]. The proof uses its Lemma 1 (p. 7) and its
  Corollaries 1 (p. 4) and 2 (p. 11).
-/

namespace MetaMathlibExt

namespace WythoffPassNear

private theorem corner (x y : ℕ) (hx : x ≤ 8) (hy : y ≤ 8)
    (h : wythoffPassGrundy x y true = 0) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  have hB := (wythoffPass_pPositions_le_eight x y hx hy).2.1.mp h
  have hA (v w : ℕ) (hv : v ≤ 8) (hw : w ≤ 8) (hm : (v, w) ∈ wythoffPassSetA) :
      wythoffPassGrundy v w false = 0 :=
    (wythoffPass_pPositions_le_eight v w hv hw).1.mpr hm
  rw [mem_wythoffPassSetB_iff] at hB
  rcases hB with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact ⟨0, 0, hA 0 0 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨1, 2, hA 1 2 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨2, 1, hA 2 1 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨3, 5, hA 3 5 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨5, 3, hA 5 3 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨4, 7, hA 4 7 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨7, 4, hA 7 4 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨4, 7, hA 4 7 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨7, 4, hA 7 4 (by norm_num) (by norm_num) (by decide), by norm_num⟩

end WythoffPassNear

/-- **P-positions with the pass available lie near Wythoff P-positions.** Let
$\mathcal{G}_1(x, y, p)$ be the Grundy number of Wythoff's game with a one-time pass, where $p = 1$
means the pass is still available and $p = 0$ gives classical Wythoff's game. For all natural
numbers $x, y$ with $\mathcal{G}_1(x, y, 1) = 0$ there exist natural numbers $v, w$ with
$\mathcal{G}_1(v, w, 0) = 0$ and $(x - v)^2 + (y - w)^2 \le 20$, that is, $(v, w)$ lies within
Euclidean distance $\sqrt{20}$ of $(x, y)$.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Theorem 5 (`integers-2025-G4-thm-5`). -/
public theorem wythoffPass_pPosition_near_wythoff_pPosition (x y : ℕ)
    (h : wythoffPassGrundy x y true = 0) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  by_cases hc : x ≤ 8 ∧ y ≤ 8
  · exact WythoffPassNear.corner x y hc.1 hc.2 h
  · exact wythoffGrundy_one_near_zero x y
      ((wythoffPassGrundy_true_eq_zero_iff x y (by omega)).mp h)

end MetaMathlibExt
