/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.InformationTheory.Hamming
import MathlibExt.Combinatorics.Coding.JohnsonBound
import Mathlib.Tactic.LinearCombination

/-!
# Binary Johnson bound in sign-correlation form

We round the real radius down and the distance lower bound up to apply the integer
Johnson bound. In the encoder specialization we count the image, not its preimages.
-/

namespace MathlibExt.InformationTheory.BinaryJohnsonBoundWanted

-- Rounding strengthens both correlation bounds: the squared centre correlation has
-- coefficient `s`, and the pairwise correlation has coefficient `s - 1`.
private theorem correlation_bound_of_integer_bound {s n e d α β : ℝ} (hs : 1 ≤ s)
    (hn : 0 < n) (hα : 0 ≤ α) (he : α * n ≤ n - 2 * e) (hd : n - 2 * d ≤ β * n)
    (hJ : s * ((n - e) ^ 2 + e ^ 2 - n * (n - d)) ≤ n * d) (hgap : β < α ^ 2) :
    s ≤ (1 - β) / (α ^ 2 - β) := by
  apply (le_div_iff₀ (sub_pos.mpr hgap)).2
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn)).mp
  have hrad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hα hn.le) he 2)
    (by linarith : 0 ≤ s)
  have hsep := mul_le_mul_of_nonneg_right hd (mul_nonneg (sub_nonneg.mpr hs) hn.le)
  linear_combination hrad + hsep + 2 * hJ

-- The integer bound does not require `d ≤ n`: even a singleton with `β < -1`
-- is covered, since it has no distinct pair to which the distance condition applies.
private theorem card_le_of_correlations {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool))
    (w : Fin n → Bool) (α β : ℝ) (hS : S.Nonempty) (hα : 0 ≤ α)
    (hpair : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
      (n : ℝ) - 2 * (hammingDist c₁ c₂ : ℝ) ≤ β * n)
    (hcentre : ∀ c ∈ S, α * n ≤ n - 2 * (hammingDist c w : ℝ)) (hgap : β < α ^ 2) :
    (S.card : ℝ) ≤ (1 - β) / (α ^ 2 - β) := by
  let e := ⌊((n : ℝ) - α * n) / 2⌋₊
  let d := ⌈((n : ℝ) - β * n) / 2⌉₊
  obtain ⟨c, hc⟩ := hS
  have he : (e : ℝ) ≤ (n - α * n) / 2 :=
    Nat.floor_le (by linarith [hcentre c hc, Nat.cast_nonneg (α := ℝ) (hammingDist c w)])
  have hd : ((n : ℝ) - β * n) / 2 ≤ d := Nat.le_ceil _
  have hqe : 2 * e ≤ n := by
    exact_mod_cast (show (2 : ℝ) * e ≤ n by linarith [mul_nonneg hα (Nat.cast_nonneg n)])
  have hJ := MathlibExt.Combinatorics.Coding.JohnsonBound.qary_johnson_bound S w
    (d := d) (e := e) (by decide) (by simpa using hqe)
    (fun x hx y hy hxy => Nat.ceil_le.mpr (by linarith [hpair x hx y hy hxy]))
    (fun x hx => Nat.le_floor (by rw [hammingDist_comm]; linarith [hcentre x hx]))
  norm_num [Fintype.card_bool] at hJ
  refine correlation_bound_of_integer_bound (n := n) (e := e) (d := d)
    (by exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr ⟨c, hc⟩))
    (by exact_mod_cast (show 0 < n from hn)) hα (by linarith) (by linarith) ?_ hgap
  exact_mod_cast hJ

public section

/-- **Binary Johnson bound in sign-correlation form.** Bits `false` and `true` represent
`0` and `1`, with signs `1` and `-1`, so the correlation is `n - 2 * hammingDist f g`.
For a nonempty finite set of distinct binary words of length `n ≥ 1`, pairwise correlations
at most `β * n` and correlations with a centre at least `α * n`, where `α ≥ 0`, imply,
when `β < α ^ 2`, `s ≤ (1 - β) / (α ^ 2 - β)`.

In particular, if a binary encoder has relative distance at least `1 / 2 - ε`, then every
word has at most `1 / (2 * δ ^ 2)` distinct codewords within relative distance `1 / 2 - δ`,
where `0 ≤ ε`, `0 < δ`, and `Real.sqrt ε ≤ δ`. Codewords are counted in the image of the
encoder.

Sources: V. Guruswami, *Algorithmic Results in List Decoding* (2006), Section 3.1,
Theorem 3.1 and Corollary 3.2, binary case; S. Arora and B. Barak, *Computational Complexity:
A Modern Approach* (2009), January 2007 web draft, Section 17.7, Theorem 17.26. -/
theorem binaryJohnsonBound (n : ℕ) (hn : 1 ≤ n) :
    (∀ (S : Finset (Fin n → Bool)) (w : Fin n → Bool) (α β : ℝ),
      (hS : S.Nonempty) → (hα : 0 ≤ α) →
      (hpair : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
        (n : ℝ) - 2 * (hammingDist c₁ c₂ : ℝ) ≤ β * (n : ℝ)) →
      (hcentre : ∀ c ∈ S, α * (n : ℝ) ≤ (n : ℝ) - 2 * (hammingDist c w : ℝ)) →
      (hgap : β < α ^ 2) →
      (S.card : ℝ) ≤ (1 - β) / (α ^ 2 - β)) ∧
    (∀ (k : ℕ) (E : (Fin k → Bool) → (Fin n → Bool)) (ε δ : ℝ),
      (hε : 0 ≤ ε) → (hδ : 0 < δ) → (hδε : Real.sqrt ε ≤ δ) →
      (hdist : ∀ x y : Fin k → Bool, E x ≠ E y →
        (1 / 2 - ε) * (n : ℝ) ≤ (hammingDist (E x) (E y) : ℝ)) →
      (w : Fin n → Bool) →
      (((Finset.univ.image E).filter fun c =>
        (hammingDist c w : ℝ) ≤ (1 / 2 - δ) * (n : ℝ)).card : ℝ) ≤
          1 / (2 * δ ^ 2)) := by
  refine ⟨card_le_of_correlations hn, ?_⟩
  intro k E ε δ hε hδ hδε hdist w
  let S := (Finset.univ.image E).filter fun c => (hammingDist c w : ℝ) ≤ (1 / 2 - δ) * n
  change (S.card : ℝ) ≤ 1 / (2 * δ ^ 2)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  have hden : 2 * δ ^ 2 ≤ (2 * δ) ^ 2 - 2 * ε := by
    linarith [(Real.sqrt_le_left hδ.le).mp hδε]
  have hpos : 0 < 2 * δ ^ 2 := by positivity
  have hgap := hpos.trans_le hden
  calc
    (S.card : ℝ) ≤ (1 - 2 * ε) / ((2 * δ) ^ 2 - 2 * ε) := by
      apply card_le_of_correlations hn S w (2 * δ) (2 * ε) hS (by positivity) _ _
        (sub_pos.mp hgap)
      · intro c hc c' hc' hne
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc').1
        linarith [hdist x y hne]
      · intro c hc
        linarith [(Finset.mem_filter.mp hc).2]
    _ ≤ 1 / ((2 * δ) ^ 2 - 2 * ε) := by gcongr; linarith
    _ ≤ 1 / (2 * δ ^ 2) := one_div_le_one_div_of_le hpos hden

end

end MathlibExt.InformationTheory.BinaryJohnsonBoundWanted
