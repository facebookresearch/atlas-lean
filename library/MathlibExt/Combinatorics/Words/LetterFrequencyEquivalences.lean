/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TFAE
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
import Mathlib.Tactic.TFAE

/-!
# Letter frequencies and position growth in binary words

For an infinite binary word in which both letters occur infinitely often and $0 < d < 1$,
the frequency of $b$ being $d$ is equivalent to the frequency of $a$ being $1-d$ and to
each letter's normalized occurrence position tending to the reciprocal of its frequency.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36,
  Theorem 30 and Lemma 28(a), p. 14.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
* The complementary-count argument follows `tendsto_relativePosition_div_of_frequency` in
  `MathlibExt.Combinatorics.Words.RelativePositionFrequency`, which also proves Lemma 28.
-/

namespace MetaMathlibExt

open Filter Topology in
/-- **Letter frequencies and the growth of the position functions.** Let $w$ be an infinite
binary word over the letters $a$ and $b$ in which both letters occur infinitely often, and let
$0 < d < 1$. For a letter $\alpha$, let $\#_\alpha(m)$ be the number of letters $\alpha$ among the
first $m$ letters of $w$, and let $p_\alpha(n)$ be the position (counting from $0$) of the $n$-th
occurrence of $\alpha$ in $w$. Then the following are equivalent: $\#_b(m)/m \to d$ as
$m \to \infty$; $\#_a(m)/m \to 1 - d$; $p_b(n)/n \to 1/d$ as $n \to \infty$;
$p_a(n)/n \to 1/(1 - d)$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 30
(`jis-2025-25.1.5-thm-30`). -/
public theorem letter_frequency_tfae {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  have hsum : ∀ᶠ m : ℕ in atTop,
      (letterCount w true m : ℝ) / m + (letterCount w false m : ℝ) / m = 1 := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hcount : letterCount w true m + letterCount w false m = m := by
      simpa [letterCount] using
        (Finset.range m).card_filter_add_card_filter_not (fun i => w i = true)
    rw [← add_div, ← Nat.cast_add, hcount, div_self (Nat.cast_ne_zero.mpr hm)]
  tfae_have 1 → 2 := fun h =>
    (tendsto_const_nhds.sub h).congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq hm).symm)
  tfae_have 2 → 1 := fun h => by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_sub_cancel] at h'
    exact h'.congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq' hm).symm)
  tfae_have 1 ↔ 3 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 d hd₀ hd₁.le
  tfae_have 2 ↔ 4 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
      (sub_pos.mpr hd₁) (sub_le_self _ hd₀.le)
  tfae_finish

end MetaMathlibExt
