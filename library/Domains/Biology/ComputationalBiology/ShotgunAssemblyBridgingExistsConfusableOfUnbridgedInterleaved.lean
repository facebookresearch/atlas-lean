/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance

/-!
# Unbridged interleaved repeats leave the observed reads unchanged

Let a sequence `s` carry an interleaved pair of maximal repeats, `A` at the positions `t₁, t₃`
and `B` at the positions `t₂, t₄`, with `B` nonempty and the four copies pairwise disjoint and
inside `s`, and let reads of length `L` start at the positions listed in `T`, each with its `L`
letters inside `s` and none of the four copies bridged. Then some sequence differs from `s`, has
the same length, and carries the same reads in the same order
(`exists_confusable_of_unbridged_interleaved_of_ne_nil`).
`exists_confusable_of_unbridged_interleaved` is the case `2 ≤ L` with `A` nonempty.
-/

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open Cslib.Algorithms.Lean.StringMatching (MatchAt)
open Cslib.Bioinformatics.Indexing.MaximalRepeats (rightChar)

/-- **Unbridged interleaved repeats leave the observed reads unchanged, for every read length.**
Let $s$ be a finite sequence, with positions counted from $0$, and let $A$ and $B$ be words, $B$
nonempty, such that $A$ occurs in $s$ at the positions $t_1$ and $t_3$, $B$ occurs at the
positions $t_2$ and $t_4$, and each of the two pairs of occurrences is maximal: the letters just
before its two occurrences differ, and so do the letters just after them, a missing letter at
either end of $s$ counting as a virtual start or end character. Let the four copies follow one
another inside $s$ without overlapping: $t_1 + |A| \le t_2$, $t_2 + |B| \le t_3$,
$t_3 + |A| \le t_4$ and $t_4 + |B| \le |s|$. Let $L$ be a read length and $T$ a list of starting
positions with $t + L \le |s|$ for every $t$ in $T$, the read at $t$ being the $L$ letters of $s$
from position $t$ on. Suppose that no read bridges any of the four copies, where the read at $t$
bridges a copy of length $\ell$ at position $c$ when $t < c$ and $c + \ell < t + L$, that is,
when it covers the letters just before and just after the copy. Then there are a sequence
$s' \ne s$ with $|s'| = |s|$ and a list $T'$ of as many starting positions as $T$, with
$t' + L \le |s'|$ for every $t'$ in $T'$, at which the reads of $s'$ are exactly the reads of $s$
at the positions of $T$, in the same order. The read length $L$ is arbitrary, and $A$ may be
empty.

Source: Derived here; it generalises the result of the [Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1)](https://github.com/facebookresearch/atlas-lean/blob/adf12ef2541ec281ab7806fdd644fb442d57c3ba/graph/roadmap/Biology/bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/exists-confusable-of-unbridged-interleav.md)
by allowing any read length $L$ and an empty word $A$. -/
public theorem exists_confusable_of_unbridged_interleaved_of_ne_nil {α : Type*} {s A B : List α}
    {L t₁ t₂ t₃ t₄ : ℕ} (T : List ℕ) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hB : B ≠ []) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₃ : ¬ IsBridged L T t₃ A.length)
    (hb₂ : ¬ IsBridged L T t₂ B.length) (hb₄ : ¬ IsBridged L T t₄ B.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) := by
  -- Exchange the gap between the first copies of `A` and `B` with the gap between their second
  -- copies, and move each read with the stretch between consecutive copy starts that contains it.
  obtain ⟨⟨-, hm₁, hm₃, -, hr⟩, ⟨-, hm₂, hm₄, -, -⟩, o₁, o₂, o₃, o₄⟩ := h
  -- A copy of `X` at `p` is followed by the rest of `s`.
  have hcopy : ∀ (X : List α) (p : ℕ), MatchAt X s p → s.drop p = X ++ s.drop (p + X.length) := by
    intro X p hX
    rw [← List.drop_drop]
    exact (List.prefix_iff_eq_append.mp hX.2).symm
  -- The letters between two positions `a ≤ b`.
  have hgap : ∀ a b : ℕ, a ≤ b → s.drop a = (s.drop a).take (b - a) ++ s.drop b := by
    intro a b hab
    have hb : s.drop b = (s.drop a).drop (b - a) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [hb, List.take_append_drop]
  have D₀ : s = s.take t₁ ++ s.drop t₁ := (List.take_append_drop t₁ s).symm
  have D₁ := hcopy A t₁ hm₁
  have D₂ := hgap (t₁ + A.length) t₂ o₁
  have D₃ := hcopy B t₂ hm₂
  have D₄ := hgap (t₂ + B.length) t₃ o₂
  have D₅ := hcopy A t₃ hm₃
  have D₆ := hgap (t₃ + A.length) t₄ o₃
  have D₇ := hcopy B t₄ hm₄
  have l₀ : (s.take t₁).length = t₁ := by rw [List.length_take]; omega
  have lx : ((s.drop (t₁ + A.length)).take (t₂ - (t₁ + A.length))).length =
      t₂ - (t₁ + A.length) := by
    rw [List.length_take, List.length_drop]; omega
  have l₁ : ((s.drop (t₂ + B.length)).take (t₃ - (t₂ + B.length))).length =
      t₃ - (t₂ + B.length) := by
    rw [List.length_take, List.length_drop]; omega
  have lz : ((s.drop (t₃ + A.length)).take (t₄ - (t₃ + A.length))).length =
      t₄ - (t₃ + A.length) := by
    rw [List.length_take, List.length_drop]; omega
  have l₂ : (s.drop (t₄ + B.length)).length = s.length - (t₄ + B.length) := List.length_drop
  generalize s.take t₁ = c₀ at D₀ l₀
  generalize (s.drop (t₁ + A.length)).take (t₂ - (t₁ + A.length)) = x at D₂ lx
  generalize (s.drop (t₂ + B.length)).take (t₃ - (t₂ + B.length)) = c₁ at D₄ l₁
  generalize (s.drop (t₃ + A.length)).take (t₄ - (t₃ + A.length)) = z at D₆ lz
  generalize s.drop (t₄ + B.length) = c₂ at D₇ l₂
  -- The suffixes of `s` at the four copies.
  have F₄ : s.drop t₄ = B ++ c₂ := D₇
  have F₃ : s.drop t₃ = (A ++ z) ++ (B ++ c₂) := by rw [D₅, D₆, F₄, List.append_assoc]
  have F₂ : s.drop t₂ = (B ++ c₁) ++ (A ++ (z ++ (B ++ c₂))) := by
    rw [D₃, D₄, F₃, List.append_assoc, List.append_assoc]
  have F₁ : s.drop t₁ = (A ++ x) ++ (B ++ (c₁ ++ (A ++ (z ++ (B ++ c₂))))) := by
    rw [D₁, D₂, F₂, List.append_assoc, List.append_assoc]
  have hdec : s = c₀ ++ (A ++ (x ++ (B ++ (c₁ ++ (A ++ (z ++ (B ++ c₂))))))) := by
    conv_lhs => rw [D₀]
    rw [F₁, List.append_assoc]
  -- The sequence with the gaps after the two copies of `A` exchanged.
  set S' : List α := c₀ ++ (A ++ (z ++ (B ++ (c₁ ++ (A ++ (x ++ (B ++ c₂))))))) with hS'
  have hlen : S'.length = s.length := by
    rw [hS', hdec]
    simp only [List.length_append]
    omega
  have hsl : s.length = t₁ + A.length + x.length + B.length + c₁.length + A.length + z.length +
      B.length + c₂.length := by
    rw [hdec]
    simp only [List.length_append]
    omega
  have hdrop : ∀ (P Q : List α) (n : ℕ), P.length = n → (P ++ Q).drop n = Q := by
    intro P Q n hn
    rw [← hn, List.drop_left]
  have G₁ : S'.drop t₁ = (A ++ z) ++ (B ++ (c₁ ++ (A ++ (x ++ (B ++ c₂))))) := by
    rw [hS', hdrop _ _ t₁ l₀, List.append_assoc]
  have G₂ : S'.drop (t₁ + t₄ - t₃) = (B ++ c₁) ++ (A ++ (x ++ (B ++ c₂))) := by
    have e : S' = (c₀ ++ A ++ z) ++ ((B ++ c₁) ++ (A ++ (x ++ (B ++ c₂)))) := by
      simp only [hS', List.append_assoc]
    rw [e, hdrop _ _ _ (by simp only [List.length_append]; omega)]
  have G₃ : S'.drop (t₁ + t₄ - t₂) = (A ++ x) ++ (B ++ c₂) := by
    have e : S' = (c₀ ++ A ++ z ++ B ++ c₁) ++ ((A ++ x) ++ (B ++ c₂)) := by
      simp only [hS', List.append_assoc]
    rw [e, hdrop _ _ _ (by simp only [List.length_append]; omega)]
  have G₄ : S'.drop t₄ = B ++ c₂ := by
    have e : S' = (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x) ++ (B ++ c₂) := by
      simp only [hS', List.append_assoc]
    rw [e, hdrop _ _ _ (by simp only [List.length_append]; omega)]
  -- Two reads agree when what follows their starts agrees on their first `L` letters.
  have hread : ∀ (S₁ S₂ P Q R₁ R₂ : List α) (i j : ℕ), S₁.drop i = P ++ (Q ++ R₁) →
      S₂.drop j = P ++ (Q ++ R₂) → L ≤ (P ++ Q).length → lmer L S₁ i = lmer L S₂ j := by
    intro S₁ S₂ P Q R₁ R₂ i j h₁ h₂ hPQ
    unfold lmer
    rw [h₁, h₂, ← List.append_assoc, ← List.append_assoc, List.take_append_of_le_length hPQ,
      List.take_append_of_le_length hPQ]
  -- A read starting before a copy that it does not bridge ends no later than the copy ends; it
  -- may end before the copy starts.
  have hend : ∀ {c ℓ : ℕ}, ¬ IsBridged L T c ℓ → ∀ t ∈ T, t < c → t + L ≤ c + ℓ := by
    intro c ℓ hb t ht htc
    by_contra hcon
    exact hb ⟨t, ht, htc, by omega⟩
  -- What follows a start `t` inside a block `P` that starts at `n`.
  have hmove : ∀ (S₁ : List α) (n t : ℕ) (P R : List α), S₁.drop n = P ++ R → n ≤ t →
      t ≤ n + P.length → S₁.drop t = P.drop (t - n) ++ R := by
    intro S₁ n t P R hn hnt htP
    rw [show t = n + (t - n) by omega, ← List.drop_drop, hn,
      List.drop_append_of_le_length (by omega), Nat.add_sub_cancel_left]
  refine ⟨S', ?_, hlen, ?_⟩
  · -- The exchanged sequence differs at the letter following the first copy of `A`.
    intro heq
    have hhead : ∀ R₁ R₂ : List α, (z ++ (B ++ R₁)).head? = (z ++ (B ++ R₂)).head? := by
      intro R₁ R₂
      cases z with
      | nil =>
          cases B with
          | nil => exact absurd rfl hB
          | cons b bs => rfl
      | cons a as => rfl
    have r₁ : rightChar s A t₁ = (z ++ (B ++ (c₁ ++ (A ++ (x ++ (B ++ c₂)))))).head? := by
      rw [rightChar, ← List.head?_drop, ← heq, hmove S' t₁ (t₁ + A.length) (A ++ z) _ G₁
        (by omega) (by simp only [List.length_append]; omega), Nat.add_sub_cancel_left,
        List.drop_left]
    have r₃ : rightChar s A t₃ = (z ++ (B ++ c₂)).head? := by
      rw [rightChar, ← List.head?_drop, D₆, F₄]
    exact hr (r₁.trans ((hhead _ _).trans r₃.symm))
  · -- Every read reappears at the start moved with its block.
    let f : ℕ → ℕ := fun t =>
      if t < t₁ then t
      else if t < t₂ then t₁ + t₄ - t₂ + (t - t₁)
      else if t < t₃ then t₁ + t₄ - t₃ + (t - t₂)
      else if t < t₄ then t₁ + (t - t₃)
      else t
    have key : ∀ t ∈ T, f t + L ≤ S'.length ∧ lmer L S' (f t) = lmer L s t := by
      intro t ht
      have hTt := hT t ht
      by_cases h1 : t < t₁
      · have b := hend hb₁ t ht h1
        have ef : f t = t := by simp only [f, h1, ↓reduceIte]
        rw [ef]
        refine ⟨by omega, ?_⟩
        have e₁ := hmove s 0 t c₀ (A ++ (x ++ (B ++ (c₁ ++ (A ++ (z ++ (B ++ c₂))))))) (by
          rw [List.drop_zero]; exact hdec) (by omega) (by omega)
        have e₂ := hmove S' 0 t c₀ (A ++ (z ++ (B ++ (c₁ ++ (A ++ (x ++ (B ++ c₂))))))) (by
          rw [List.drop_zero]) (by omega) (by omega)
        exact hread S' s (c₀.drop (t - 0)) A _ _ t t e₂ e₁
          (by simp only [List.length_append, List.length_drop]; omega)
      by_cases h2 : t < t₂
      · have b := hend hb₂ t ht h2
        have ef : f t = t₁ + t₄ - t₂ + (t - t₁) := by simp only [f, h1, h2, ↓reduceIte]
        rw [ef]
        refine ⟨by omega, ?_⟩
        have e₁ := hmove s t₁ t (A ++ x) _ F₁ (by omega) (by simp only [List.length_append]; omega)
        have e₂ := hmove S' (t₁ + t₄ - t₂) (t₁ + t₄ - t₂ + (t - t₁)) (A ++ x) _ G₃ (by omega)
          (by simp only [List.length_append]; omega)
        rw [show t₁ + t₄ - t₂ + (t - t₁) - (t₁ + t₄ - t₂) = t - t₁ by omega] at e₂
        exact hread S' s _ B _ _ _ t e₂ e₁
          (by simp only [List.length_append, List.length_drop]; omega)
      by_cases h3 : t < t₃
      · have b := hend hb₃ t ht h3
        have ef : f t = t₁ + t₄ - t₃ + (t - t₂) := by simp only [f, h1, h2, h3, ↓reduceIte]
        rw [ef]
        refine ⟨by omega, ?_⟩
        have e₁ := hmove s t₂ t (B ++ c₁) _ F₂ (by omega) (by simp only [List.length_append]; omega)
        have e₂ := hmove S' (t₁ + t₄ - t₃) (t₁ + t₄ - t₃ + (t - t₂)) (B ++ c₁) _ G₂ (by omega)
          (by simp only [List.length_append]; omega)
        rw [show t₁ + t₄ - t₃ + (t - t₂) - (t₁ + t₄ - t₃) = t - t₂ by omega] at e₂
        exact hread S' s _ A _ _ _ t e₂ e₁
          (by simp only [List.length_append, List.length_drop]; omega)
      by_cases h4 : t < t₄
      · have b := hend hb₄ t ht h4
        have ef : f t = t₁ + (t - t₃) := by simp only [f, h1, h2, h3, h4, ↓reduceIte]
        rw [ef]
        refine ⟨by omega, ?_⟩
        have e₁ := hmove s t₃ t (A ++ z) _ F₃ (by omega) (by simp only [List.length_append]; omega)
        have e₂ := hmove S' t₁ (t₁ + (t - t₃)) (A ++ z) _ G₁ (by omega)
          (by simp only [List.length_append]; omega)
        rw [show t₁ + (t - t₃) - t₁ = t - t₃ by omega] at e₂
        exact hread S' s _ B _ _ _ t e₂ e₁
          (by simp only [List.length_append, List.length_drop]; omega)
      · have ef : f t = t := by simp only [f, h1, h2, h3, h4, ↓reduceIte]
        rw [ef]
        refine ⟨by omega, ?_⟩
        have e : S'.drop t = s.drop t := by
          rw [show t = t₄ + (t - t₄) by omega, ← List.drop_drop, ← List.drop_drop, F₄, G₄]
        unfold lmer
        rw [e]
    refine ⟨T.map f, List.length_map _, ?_, ?_⟩
    · intro t' ht'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      exact (key t ht).1
    · rw [List.map_map]
      exact List.map_congr_left fun t ht => (key t ht).2

end Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

namespace WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

-- `hL` and `hA` are kept from the wanted statement;
-- `exists_confusable_of_unbridged_interleaved_of_ne_nil` does not need them.
set_option linter.unusedVariables false in
/-- **Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃` and `B`
at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise disjoint and
inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`,
and each have its `L` letters inside `s`; and let none of the four copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a pair of interleaved repeats whose copies are all
unbridged. -/
@[nolint unusedArguments]
public theorem exists_confusable_of_unbridged_interleaved {α : Type*} {s A B : List α}
    {L t₁ t₂ t₃ t₄ : ℕ} (T : List ℕ) (hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (hB : B ≠ []) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₃ : ¬ IsBridged L T t₃ A.length)
    (hb₂ : ¬ IsBridged L T t₂ B.length) (hb₄ : ¬ IsBridged L T t₄ B.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) :=
  exists_confusable_of_unbridged_interleaved_of_ne_nil T hT hB h hb₁ hb₃ hb₂ hb₄

end WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted
