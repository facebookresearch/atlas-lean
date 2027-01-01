/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexity
public import CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP

/-!
# Substring complexity is at most the attractor size

Let `Γ` be a string attractor of a string `T`. For each length `k ≥ 1`, the count `d_k(T)` of
distinct length-`k` substrings of `T` is at most `k * |Γ|`, and the substring complexity `δ(T)` is
at most `|Γ|`. Equivalently, `δ(T) ≤ γ(T)`, where `γ(T)` is the least size of a string attractor
of `T`.

## Main results

* `Cslib.CombinatoricsOnWords.substringComplexity_le_card_of_isStringAttractor`: both bounds.

## Implementation notes

Strings and attractors are those of
`MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor.IsStringAttractor`: lists of natural
numbers, with zero-based positions. The counts `d_k(T)` are `distinctSubstringCount T k` and
`δ(T)` is `substringComplexity T`, both from
`CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexity`, specialized to letters in `ℕ`.

The case `k = 1`, where `d_1(T)` counts the distinct letters of `T`, is the letter bound of main's
`WantedExt.ComputerScience.StringAttractors.card_le_card_of_isStringAttractor`.

The proof follows the sources: each length-`k` substring occurs as some `T[i' .. j']` covering a
position `p ∈ Γ`, so it is determined by `p` and the offset `p - i' < k`, which leaves at most
`k * |Γ|` possibilities.

## References

* T. Kociumaka, G. Navarro and N. Prezza, *Toward a Definitive Compressibility Measure for
  Repetitive Sequences*, IEEE Transactions on Information Theory 69(4) (2023) (not read;
  unverified); read as arXiv:1910.02151v3, titled there *Towards a Definitive Compressibility
  Measure for Repetitive Sequences*: Definitions II.1 and II.3 and Lemma II.4 with its proof
  (PDF p. 3).
* A. R. Christiansen, M. B. Ettienne, T. Kociumaka, G. Navarro and N. Prezza, *Optimal-Time
  Dictionary-Compressed Indexes*, ACM Transactions on Algorithms 17(1) (2021) (not read;
  unverified); read as arXiv:1811.12779v6: Section 5.1, Definition 5.5 and Lemma 5.6 with its
  proof (PDF p. 15).
-/

public section

namespace Cslib.CombinatoricsOnWords

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

-- A substring of length `k ≥ 1` of `T` is `T[p - o .. p - o + k - 1]` for some position `p` of
-- the attractor and some offset `o < k`.
private theorem exists_mem_eq_substring_of_isStringAttractor {T : List ℕ} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) {k : ℕ} (hk : 1 ≤ k) {s : List ℕ} (hs : s.IsInfix T)
    (hlen : s.length = k) : ∃ p ∈ Γ, ∃ o < k, substring T (p - o) (p - o + k - 1) = s := by
  obtain ⟨u, v, rfl⟩ := hs
  have hT : (u ++ s ++ v).length = u.length + k + v.length := by simp [hlen]; omega
  have hsub : substring (u ++ s ++ v) u.length (u.length + k - 1) = s := by
    unfold substring
    rw [show u.length + k - 1 + 1 - u.length = k by omega, List.append_assoc,
      List.drop_left, ← hlen, List.take_left]
  obtain ⟨i', j', hij', hj', heq, x, hx, hix, hxj⟩ :=
    hΓ.2 u.length (u.length + k - 1) (by omega) (by omega)
  have hlen' : (substring (u ++ s ++ v) i' j').length = j' + 1 - i' := by
    unfold substring
    simp only [List.length_take, List.length_drop]
    omega
  rw [heq, hsub, hlen] at hlen'
  refine ⟨x, hx, x - i', by omega, ?_⟩
  rw [show x - (x - i') = i' by omega, show i' + k - 1 = j' by omega, heq, hsub]

-- The count bound `d_k(T) ≤ k * |Γ|`.
private theorem distinctSubstringCount_le_mul_card {T : List ℕ} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) {k : ℕ} (hk : 1 ≤ k) :
    distinctSubstringCount T k ≤ k * Γ.card := by
  classical
  let f : ℕ × ℕ → List ℕ := fun po ↦ substring T (po.1 - po.2) (po.1 - po.2 + k - 1)
  have hsub : {s : List ℕ | s.IsInfix T ∧ s.length = k} ⊆
      (((Γ ×ˢ Finset.range k).image f : Finset (List ℕ)) : Set (List ℕ)) := by
    rintro s ⟨hs, hlen⟩
    obtain ⟨p, hp, o, ho, heq⟩ := exists_mem_eq_substring_of_isStringAttractor hΓ hk hs hlen
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(p, o), ⟨hp, ho⟩, heq⟩
  calc distinctSubstringCount T k
      ≤ (((Γ ×ˢ Finset.range k).image f : Finset (List ℕ)) : Set (List ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Γ ×ˢ Finset.range k).image f).card := Set.ncard_coe_finset _
    _ ≤ (Γ ×ˢ Finset.range k).card := Finset.card_image_le
    _ = k * Γ.card := by rw [Finset.card_product, Finset.card_range, mul_comm]

/-- **Substring complexity is at most the attractor size.** Let `Γ` be a string attractor of a
string `T` (`IsStringAttractor T Γ`). For every `k ≥ 1`, the number `d_k(T)` of distinct
substrings of `T` of length `k` (`distinctSubstringCount T k`) is at most `k * |Γ|`, and the
substring complexity `δ(T) = max_{k ≥ 1} d_k(T) / k` (`substringComplexity T`) is at most `|Γ|`.
Equivalently, `δ(T) ≤ γ(T)`, the least size of a string attractor of `T`.

Source: the ATLAS roadmap page *Substring complexity is at most the attractor size*;
T. Kociumaka, G. Navarro and N. Prezza, *Toward a Definitive Compressibility Measure for
Repetitive Sequences*, IEEE Transactions on Information Theory 69(4) (2023) (not read;
unverified); read as arXiv:1910.02151v3, titled there *Towards a Definitive Compressibility
Measure for Repetitive Sequences*: Lemma II.4 and its proof (PDF p. 3); A. R. Christiansen,
M. B. Ettienne, T. Kociumaka, G. Navarro and N. Prezza, *Optimal-Time Dictionary-Compressed
Indexes*, ACM Transactions on Algorithms 17(1) (2021) (not read; unverified); read as
arXiv:1811.12779v6: Lemma 5.6 and its proof (PDF p. 15). -/
theorem substringComplexity_le_card_of_isStringAttractor {T : List ℕ} {Γ : Finset ℕ}
    (hΓ : IsStringAttractor T Γ) :
    (∀ k, 1 ≤ k → distinctSubstringCount T k ≤ k * Γ.card) ∧
      (substringComplexity T).val ≤ Γ.card := by
  refine ⟨fun k hk ↦ distinctSubstringCount_le_mul_card hΓ hk, ?_⟩
  obtain ⟨k, hk, hδ⟩ := (substringComplexity T).property.1
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [hδ, div_le_iff₀ hk']
  have h := distinctSubstringCount_le_mul_card hΓ hk
  rw [mul_comm] at h
  exact_mod_cast h

end Cslib.CombinatoricsOnWords
