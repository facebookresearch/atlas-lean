/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords

/-!
# Relative position and runs of letters

Inside a run, successive occurrences of its letter are one position apart. The other letter's
positions increase by at least one, so the sign of the relative-position increment is determined.
-/

namespace MetaMathlibExt

private theorem position_lt_next {w : ℕ → Bool} {α : Bool} (h : {i | w i = α}.Infinite)
    {n : ℕ} (hn : 1 ≤ n) : letterPosition w α n < letterPosition w α (n + 1) :=
  Nat.nth_strictMono h (show n - 1 < n + 1 - 1 by omega)

-- Lemma 13 starts at a positive occurrence rank `m` and uses offsets starting at zero.
-- The increment window in Lemma 14 instead starts at offset one from `m - 1`.
private theorem unit_gaps_of_run {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true)
    {α : Bool} {k : ℕ} (hr : ∃ i, ∀ j < k, w (i + j) = α) :
    ∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 →
      letterPosition w α (n + j + 1) - letterPosition w α (n + j) = 1 := by
  by_cases hk : 1 ≤ k
  · have runs := subword_run_iff_letterPosition_diff hw h₀ hk
    obtain ⟨m, hm, h⟩ : ∃ m, 1 ≤ m ∧ ∀ j < k - 1,
        letterPosition w α (m + j + 1) - letterPosition w α (m + j) = 1 := by
      cases α
      · exact runs.2.1.mp hr
      · exact runs.2.2.mp hr
    refine ⟨m - 1, fun j hj hjk => ?_⟩
    rw [show m - 1 + j = m + (j - 1) by omega]
    exact h (j - 1) (by omega)
  · exact ⟨0, fun j hj hjk => by omega⟩

private theorem two_false_iff {w : ℕ → Bool} :
    (∃ i, ∀ j < 2, w (i + j) = false) ↔ ∃ i, w i = false ∧ w (i + 1) = false := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, by simpa using h 0 (by decide), h 1 (by decide)⟩
  · rintro ⟨i, hi, hi'⟩
    refine ⟨i, fun j hj => ?_⟩
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · simpa using hi
    · exact hi'

/-- **Monotonicity of the relative position function and runs of letters.** Let $w$ be an
infinite word over $\{a, b\}$ that starts with $a$ and in which both letters occur infinitely
often, let $r$ be its relative position function, and write $\Delta r(n) = r(n+1) - r(n)$. A
factor of $w$ is a block of consecutive letters. (a) If $r(n) < r(n+1)$ for all $n \ge 1$, then
$bb$ is not a factor of $w$. (b) If $bb$ is not a factor of $w$, then $r(n) \le r(n+1)$ for all
$n \ge 1$. (c) For every $k \ge 0$, if $b^k$ is a factor of $w$, then there is $n \ge 0$ with
$\Delta r(n+j) \le 0$ for all $1 \le j \le k - 1$. (d) For every $k \ge 0$, if $a^k$ is a factor
of $w$, then there is $n \ge 0$ with $\Delta r(n+j) \ge 0$ for all $1 \le j \le k - 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 14
(`jis-2025-25.1.5-lem-14`). -/
public theorem relativePosition_monotonicity_runs {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    let r := relativePosition w
    ((∀ n, 1 ≤ n → r n < r (n + 1)) → ¬ ∃ i, w i = false ∧ w (i + 1) = false) ∧
      ((¬ ∃ i, w i = false ∧ w (i + 1) = false) → ∀ n, 1 ≤ n → r n ≤ r (n + 1)) ∧
      (∀ k, (∃ i, ∀ j < k, w (i + j) = false) →
        ∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 → r (n + j + 1) - r (n + j) ≤ 0) ∧
      (∀ k, (∃ i, ∀ j < k, w (i + j) = true) →
        ∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 → 0 ≤ r (n + j + 1) - r (n + j)) := by
  have nonpos_of_false_run (k : ℕ) (hr : ∃ i, ∀ j < k, w (i + j) = false) :
      ∃ n, ∀ j, 1 ≤ j → j ≤ k - 1 →
        relativePosition w (n + j + 1) - relativePosition w (n + j) ≤ 0 := by
    obtain ⟨n, h⟩ := unit_gaps_of_run hw h₀ hr
    refine ⟨n, fun j hj hjk => ?_⟩
    have := h j hj hjk
    have := position_lt_next hw.1 (n := n + j) (by omega)
    unfold relativePosition
    omega
  refine ⟨?_, ?_, nonpos_of_false_run, ?_⟩
  · intro hstrict hbb
    obtain ⟨n, h⟩ := nonpos_of_false_run 2 (two_false_iff.mpr hbb)
    have := h 1 le_rfl (by decide)
    have := hstrict (n + 1) (by omega)
    omega
  · intro hbb n hn
    have noRun := mt two_false_iff.mp hbb
    have ha : letterPosition w true (n + 1) - letterPosition w true n ≤ 2 := by
      apply Nat.le_of_not_gt
      exact fun h => noRun ((subword_run_iff_letterPosition_diff hw h₀ (k := 2) (by decide)).1.mpr
        ⟨n, hn, h⟩)
    have hb := position_lt_next hw.2 hn
    have hsep : letterPosition w false (n + 1) ≠ letterPosition w false n + 1 := by
      intro heq
      apply hbb
      refine ⟨letterPosition w false n, Nat.nth_mem_of_infinite hw.2 _, ?_⟩
      rw [← heq]
      exact Nat.nth_mem_of_infinite hw.2 _
    unfold relativePosition
    omega
  · intro k hr
    obtain ⟨n, h⟩ := unit_gaps_of_run hw h₀ hr
    refine ⟨n, fun j hj hjk => ?_⟩
    have := h j hj hjk
    have := position_lt_next hw.2 (n := n + j) (by omega)
    unfold relativePosition
    omega

end MetaMathlibExt
