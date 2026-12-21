/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card

/-! # Abelian factor complexity of finite words

Two contiguous factors with the same multiplicity of each letter represent the same abelian
factor. We represent its Parikh vector by the multiset of letters: `Multiset.ext` and
`Multiset.coe_count` identify list multisets with the same counts. The alphabet bound counts
multisets of a fixed cardinality; the length bound counts possible starting positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly

/-- The distinct multisets of letters of the contiguous length-`n` factors of a finite word.
Positions and permutations of the same multiset do not count separately. -/
def abelianFactors {α : Type*} [DecidableEq α] (w : List α) (n : ℕ) : Finset (Multiset α) :=
  (DeBruijn.kmers n w).toFinset.image fun v : List α => (v : Multiset α)

/-- The abelian factor complexity of `w` at length `n`: the number of distinct letter
multiplicity vectors of its contiguous length-`n` factors. -/
def abelianFactorComplexity {α : Type*} [DecidableEq α] (w : List α) (n : ℕ) : ℕ :=
  (abelianFactors w n).card

private theorem length_of_mem_kmers {α : Type*} {w v : List α} {n : ℕ}
    (hv : v ∈ DeBruijn.kmers n w) : v.length = n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have hi' : i < w.length + 1 - n := List.mem_range.mp hi
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private theorem card_of_mem_abelianFactors {α : Type*} [DecidableEq α]
    {w : List α} {n : ℕ} {p : Multiset α} (hp : p ∈ abelianFactors w n) : p.card = n := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  rw [Multiset.coe_card]
  exact length_of_mem_kmers (List.mem_toFinset.mp hv)

/-- Over a finite alphabet with `q` letters, at most `(q + n - 1).choose n` distinct
letter multisets occur in the length-`n` factors of a finite word. This counts all size-`n`
multisets over the alphabet, whether or not the word contains them. -/
theorem abelianFactorComplexity_le_alphabet {α : Type*} [DecidableEq α] [Fintype α]
    (w : List α) (n : ℕ) :
    abelianFactorComplexity w n ≤ (Fintype.card α + n - 1).choose n := by
  let f : ↥(abelianFactors w n) → Sym α n := fun p =>
    ⟨p.val, card_of_mem_abelianFactors p.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Sym α n => (p : Multiset α)) h)
  simpa only [Fintype.card_coe, Sym.card_sym_eq_choose, abelianFactorComplexity] using
    Fintype.card_le_of_injective f hf

private theorem abelianFactorComplexity_le_positions {α : Type*} [DecidableEq α]
    (w : List α) (n : ℕ) : abelianFactorComplexity w n ≤ w.length + 1 - n := by
  unfold abelianFactorComplexity abelianFactors
  calc
    _ ≤ (DeBruijn.kmers n w).toFinset.card := Finset.card_image_le
    _ ≤ (DeBruijn.kmers n w).length := List.toFinset_card_le _
    _ = w.length + 1 - n := by simp [DeBruijn.kmers]

private theorem abelianFactorComplexity_pos {α : Type*} [DecidableEq α]
    (w : List α) (n : ℕ) (hn : n ≤ w.length) : 0 < abelianFactorComplexity w n := by
  apply Finset.card_pos.mpr
  refine ⟨(w.take n : Multiset α), Finset.mem_image.mpr ⟨w.take n, ?_, rfl⟩⟩
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨0, List.mem_range.mpr (by omega), by simp⟩

/-- **Upper bound and necessary length for full abelian complexity.** Over a four-letter alphabet,
there are between one and $\binom{n+3}{3}$ distinct Parikh vectors at each valid positive length
$n$. If full complexity is attained at length $m$, then the word has length at least
$\binom{m+3}{3}+m-1$. The length bound only needs full complexity at $m$, not at the shorter
lengths. It is a lower bound, not a claim that this length suffices.

C. Wu, J. Chen, Y. Liu, and X. Hu, *Improved prediction of regulatory element using hybrid
abelian complexity features with DNA sequences*, IJMS 20 (2019), 1704, §3.3 (definition)
and §3.4 (Theorems 2–3), <https://doi.org/10.3390/ijms20071704>. -/
theorem abelianFactorComplexity_four_letter_bounds (w : List (Fin 4)) :
    (∀ n : ℕ, 0 < n → n ≤ w.length →
      1 ≤ abelianFactorComplexity w n ∧ abelianFactorComplexity w n ≤ (n + 3).choose 3) ∧
    (∀ m : ℕ, abelianFactorComplexity w m = (m + 3).choose 3 →
      (m + 3).choose 3 + m - 1 ≤ w.length) := by
  constructor
  · intro n _ hn
    refine ⟨abelianFactorComplexity_pos w n hn, ?_⟩
    have h := abelianFactorComplexity_le_alphabet w n
    have heq : Fintype.card (Fin 4) + n - 1 = n + 3 := by simp; omega
    rwa [heq, Nat.choose_symm_add] at h
  · intro m heq
    have hb := abelianFactorComplexity_le_positions w m
    have hp : 0 < (m + 3).choose 3 := Nat.choose_pos (by omega)
    omega

end Cslib.Bioinformatics.Assembly
