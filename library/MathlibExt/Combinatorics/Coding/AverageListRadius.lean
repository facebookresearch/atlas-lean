/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
import Mathlib.Tactic

/-!
# Comparing ordinary and average-radius list decoding

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.12(1)–(3), pp. 154–155. The exercise asks for
comparisons between ordinary and average-radius lists. Here the average is normalized by all
L+1 words, rather than by the printed factor 1/L, and absolute radii and rounding are handled
explicitly.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.ListDecoding

open Finset

variable {A : Type*} [DecidableEq A] {n L M : ℕ}

/-- **Average-radius list decoding.** Fix a finite code $C$ of words of length $n$ on an
alphabet with decidable equality, a real radius $r$ in symbol positions, and a natural list
budget $L$. At each center $y$, every set of $L+1$ distinct codewords must have mean Hamming
distance strictly greater than $r$ from $y$. Hamming distance counts differing symbols.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.12(1)–(3), pp. 154–155. Part (2) describes an
average-radius condition on L+1 distinct words. Here it is the arithmetic mean over those L+1
words, required to exceed a real radius measured in positions. -/
def IsAverageListDecodable (C : Finset (Fin n → A)) (r : ℝ) (L : ℕ) : Prop :=
  ∀ (y : Fin n → A) (S : Finset (Fin n → A)), S ⊆ C → S.card = L + 1 →
    (L + 1 : ℝ) * r < ∑ c ∈ S, (hammingDist y c : ℝ)

/-- **From mean distance to the Hamming-ball bound.** For a finite code on length-$n$ words
with decidable alphabet equality and real $r\ge0$, assume that any $L+1$ distinct codewords
have mean distance greater than $r$ from every center. No closed Hamming ball of integer
radius $\lfloor r\rfloor$ contains more than $L$ codewords.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.12(1)–(3), pp. 154–155. Parts (1)–(2) ask for the
implication to ordinary lists. Here the proof uses the arithmetic mean over L+1 words and
bounds the number in a closed ball of radius ⌊r⌋. -/
theorem IsAverageListDecodable.ball_bound {C : Finset (Fin n → A)} {r : ℝ} (hr : 0 ≤ r)
    (h : IsAverageListDecodable C r L) : IsListDecodable C ⌊r⌋₊ L := by
  intro y
  by_contra! hbig
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hbig)
  have hgt := h y S (hs.trans (filter_subset _ C)) hc
  have hle : ∑ c ∈ S, (hammingDist y c : ℝ) ≤ ∑ _c ∈ S, r := by
    apply sum_le_sum
    intro c hc'
    exact (Nat.le_floor_iff hr).mp (mem_filter.mp (hs hc')).2
  exact hgt.not_ge (by simpa [hc, nsmul_eq_mul] using hle)

/-- **Radius loss in the reverse direction.** Let $C$ be a finite code over an alphabet with
 decidable equality and let $r\ge0$ be a real radius measured in symbols. Suppose that at most
 $L$ words of $C$ belong to each closed Hamming ball of radius $\lfloor r\rfloor$. Fix a real
 $g<1$ and a natural $M$ with $L\le g(M+1)$. Any $M+1$ distinct words of $C$ have mean
 distance above $(1-g)r$ from each center.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.12(1)–(3), pp. 154–155. Part (3) asks for a
reverse implication after losing a fraction γ of the relative radius. Here with the full-list
arithmetic mean the sufficient finite condition L≤g(M+1), g<1, gives the radius (1−g)r for
lists of M+1 words. -/
theorem average_of_ball_bound {C : Finset (Fin n → A)} {r g : ℝ} (hr : 0 ≤ r)
    (hg' : g < 1) (hLM : (L : ℝ) ≤ g * (M + 1))
    (h : IsListDecodable C ⌊r⌋₊ L) : IsAverageListDecodable C ((1 - g) * r) M := by
  intro y S hS hc
  let T := S.filter fun c ↦ hammingDist y c ≤ ⌊r⌋₊
  let U := S \ T
  have ht : T ⊆ S := filter_subset _ _
  have hu : U ⊆ S := sdiff_subset
  have hpart : U.card + T.card = M + 1 := (card_sdiff_add_card_eq_card ht).trans hc
  have htc : T.card ≤ L := (card_le_card (filter_subset_filter _ hS)).trans (h y)
  have hm : (0 : ℝ) < M + 1 := by positivity
  have htc' : (T.card : ℝ) ≤ L := by exact_mod_cast htc
  have hpart' : (U.card : ℝ) + T.card = M + 1 := by exact_mod_cast hpart
  have hfrac : (1 - g) * (M + 1) ≤ U.card := by linarith only [hLM, hpart', htc']
  have hu' : U.Nonempty := by
    apply card_pos.mp
    have hpos := (mul_pos (sub_pos.mpr hg') hm).trans_le hfrac
    exact_mod_cast hpos
  have hstrict : ∑ _c ∈ U, r < ∑ c ∈ U, (hammingDist y c : ℝ) := by
    apply sum_lt_sum_of_nonempty hu'
    intro c hc'
    have hfar : ¬ hammingDist y c ≤ ⌊r⌋₊ := fun hle ↦ (mem_sdiff.mp hc').2
      (mem_filter.mpr ⟨hu hc', hle⟩)
    exact (Nat.floor_lt hr).mp (lt_of_not_ge hfar)
  have hsub : ∑ c ∈ U, (hammingDist y c : ℝ) ≤ ∑ c ∈ S, (hammingDist y c : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ by positivity)
  calc
    (M + 1 : ℝ) * ((1 - g) * r) = ((1 - g) * (M + 1)) * r := by ring
    _ ≤ U.card * r := mul_le_mul_of_nonneg_right hfrac hr
    _ = ∑ _c ∈ U, r := by simp [nsmul_eq_mul]
    _ < _ := hstrict.trans_le hsub

/-- **A sufficient average-radius list budget.** Take a finite length-$n$ code on an alphabet
with decidable equality and fix $r\ge0$ and $0<g<1$. If every ball of radius $\lfloor r\rfloor$
covers at most $L$ codewords, then every set of $\lceil L/g\rceil+1$ distinct codewords is at
mean Hamming distance greater than $(1-g)r$ from each center.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.12(1)–(3), pp. 154–155. Part (3) asks for the
ceiling list budget when 0<γ<ρ. Here the full-list mean and absolute radius convention give
budget ⌈L/g⌉ for every 0<g<1 and nonnegative r. -/
theorem average_of_ball_bound_ceil {C : Finset (Fin n → A)} {r g : ℝ} (hr : 0 ≤ r)
    (hg : 0 < g) (hg' : g < 1) (h : IsListDecodable C ⌊r⌋₊ L) :
    IsAverageListDecodable C ((1 - g) * r) ⌈(L : ℝ) / g⌉₊ := by
  apply average_of_ball_bound hr hg' _ h
  have hle := (div_le_iff₀ hg).mp (Nat.le_ceil ((L : ℝ) / g))
  linarith

end MathlibExt.Combinatorics.Coding.ListDecoding
