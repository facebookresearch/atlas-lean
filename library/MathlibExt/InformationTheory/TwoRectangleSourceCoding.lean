/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.CardEmbedding

namespace InformationTheory

open Function

private def paired {A B C D M N : Type*} (ex : A ⊕ B → M) (ey : C ⊕ D → N) :
    (A × C) ⊕ (B × D) → M × N
  | .inl z => (ex (.inl z.1), ey (.inl z.2))
  | .inr z => (ex (.inr z.1), ey (.inr z.2))

private lemma injectiveOfBranches {A B U : Type*} (f : A ⊕ B → U)
    (hl : Injective (fun a : A => f (.inl a)))
    (hr : Injective (fun b : B => f (.inr b)))
    (hs : ∀ (a : A) (b : B), f (.inl a) ≠ f (.inr b)) : Injective f := by
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl a' => exact congrArg (fun x : A => (Sum.inl x : A ⊕ B)) (hl h)
    | inr b => exact (hs a b h).elim
  | inr b =>
    cases v with
    | inl a => exact (hs a b h.symm).elim
    | inr b' => exact congrArg (fun x : B => (Sum.inr x : A ⊕ B)) (hr h)

private lemma recoverFactors {X Y M N : Type*} [Nonempty X] [Nonempty Y]
    (f : X → M) (g : Y → N)
    (h : Injective (fun z : X × Y => (f z.1, g z.2))) :
    Injective f ∧ Injective g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  constructor
  · intro x x' e
    have hh : (x, y₀) = (x', y₀) := h (Prod.ext e rfl)
    exact congrArg Prod.fst hh
  · intro y y' e
    have hh : (x₀, y) = (x₀, y') := h (Prod.ext rfl e)
    exact congrArg Prod.snd hh

private lemma decoderOfSeparation {A B C D M N : Type*} [Nonempty A] [Nonempty C]
    (ex : A ⊕ B → M) (ey : C ⊕ D → N)
    (ha : Injective (fun x : A => ex (.inl x)))
    (hb : Injective (fun x : B => ex (.inr x)))
    (hc : Injective (fun y : C => ey (.inl y)))
    (hd : Injective (fun y : D => ey (.inr y)))
    (hs : (∀ (a : A) (b : B), ex (.inl a) ≠ ex (.inr b)) ∨
          (∀ (c : C) (d : D), ey (.inl c) ≠ ey (.inr d))) :
    ∃ dec : M × N → (A × C) ⊕ (B × D),
      (∀ a c, dec (ex (.inl a), ey (.inl c)) = .inl (a, c)) ∧
      (∀ b d, dec (ex (.inr b), ey (.inr d)) = .inr (b, d)) := by
  classical
  have h : Injective (paired ex ey) := by
    apply injectiveOfBranches
    · intro u v e
      exact Prod.ext (ha (congrArg Prod.fst e)) (hc (congrArg Prod.snd e))
    · intro u v e
      exact Prod.ext (hb (congrArg Prod.fst e)) (hd (congrArg Prod.snd e))
    · intro u v e
      rcases hs with hx | hy
      · exact hx u.1 v.1 (congrArg Prod.fst e)
      · exact hy u.2 v.2 (congrArg Prod.snd e)
  let _ : Nonempty ((A × C) ⊕ (B × D)) :=
    ⟨.inl (Classical.choice ‹Nonempty A›, Classical.choice ‹Nonempty C›)⟩
  exact ⟨invFun (paired ex ey),
    fun a c => leftInverse_invFun h (.inl (a, c)),
    fun b d => leftInverse_invFun h (.inr (b, d))⟩

/-- **Exact separate-encoder budgets for two disjoint support rectangles.**
The first terminal sees a letter in `A` or `B`, and the second sees one in `C` or `D`.
Every pair in `A × C` and in `B × D` is possible, and no other pair is possible.
Separate encoders with message alphabets `M` and `N` admit a joint zero-error decoder
exactly when one terminal can encode its whole alphabet and the other can encode each
of its two alphabets separately. No probabilities or block limits enter the criterion.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.7, p. 266, asks for the separate-encoder rate region
for coordinate observations of a square in two orientations. Its diamond orientation gives
two disjoint support rectangles. The exact one-shot zero-error criterion for arbitrary finite
nonempty rectangles is proved here; the asymptotic rate region is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_rectangle_source_coding (A B C D M N : Type*)
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype M] [Fintype N]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] :
    (∃ (ex : A ⊕ B → M) (ey : C ⊕ D → N) (dec : M × N → (A × C) ⊕ (B × D)),
      (∀ a c, dec (ex (.inl a), ey (.inl c)) = .inl (a, c)) ∧
      (∀ b d, dec (ex (.inr b), ey (.inr d)) = .inr (b, d))) ↔
    (Fintype.card A + Fintype.card B ≤ Fintype.card M ∧
      Fintype.card C ≤ Fintype.card N ∧ Fintype.card D ≤ Fintype.card N) ∨
    (Fintype.card A ≤ Fintype.card M ∧ Fintype.card B ≤ Fintype.card M ∧
      Fintype.card C + Fintype.card D ≤ Fintype.card N) := by
  classical
  constructor
  · rintro ⟨ex, ey, dec, h₀, h₁⟩
    have back : LeftInverse dec (paired ex ey) := by
      intro z
      cases z with
      | inl u => exact h₀ u.1 u.2
      | inr v => exact h₁ v.1 v.2
    have leftBlock : Injective (fun u : A × C => paired ex ey (.inl u)) :=
      back.injective.comp Sum.inl_injective
    have rightBlock : Injective (fun v : B × D => paired ex ey (.inr v)) :=
      back.injective.comp Sum.inr_injective
    obtain ⟨ha, hc⟩ := recoverFactors
      (fun a : A => ex (.inl a)) (fun c : C => ey (.inl c)) leftBlock
    obtain ⟨hb, hd⟩ := recoverFactors
      (fun b : B => ex (.inr b)) (fun d : D => ey (.inr d)) rightBlock
    by_cases hx : ∀ (a : A) (b : B), ex (.inl a) ≠ ex (.inr b)
    · left
      refine ⟨?_, Fintype.card_le_of_injective _ hc, Fintype.card_le_of_injective _ hd⟩
      simpa only [Fintype.card_sum] using
        Fintype.card_le_of_injective ex (injectiveOfBranches ex ha hb hx)
    · have hy (c : C) (d : D) : ey (.inl c) ≠ ey (.inr d) := by
        intro jy
        apply hx
        intro a b jx
        have collision : paired ex ey (.inl (a, c)) = paired ex ey (.inr (b, d)) :=
          Prod.ext jx jy
        exact Sum.inl_ne_inr (back.injective collision)
      right
      refine ⟨Fintype.card_le_of_injective _ ha, Fintype.card_le_of_injective _ hb, ?_⟩
      simpa only [Fintype.card_sum] using
        Fintype.card_le_of_injective ey (injectiveOfBranches ey hc hd hy)
  · rintro (⟨hab, hc, hd⟩ | ⟨ha, hb, hcd⟩)
    · obtain ⟨e⟩ : Nonempty ((A ⊕ B) ↪ M) :=
        Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_sum] using hab)
      obtain ⟨u⟩ : Nonempty (C ↪ N) := Function.Embedding.nonempty_of_card_le hc
      obtain ⟨v⟩ : Nonempty (D ↪ N) := Function.Embedding.nonempty_of_card_le hd
      let ey : C ⊕ D → N := Sum.elim (fun c => u c) (fun d => v d)
      refine ⟨e, ey, ?_⟩
      exact decoderOfSeparation e ey
        (e.injective.comp Sum.inl_injective) (e.injective.comp Sum.inr_injective)
        u.injective v.injective (Or.inl (fun _ _ h => Sum.inl_ne_inr (e.injective h)))
    · obtain ⟨u⟩ : Nonempty (A ↪ M) := Function.Embedding.nonempty_of_card_le ha
      obtain ⟨v⟩ : Nonempty (B ↪ M) := Function.Embedding.nonempty_of_card_le hb
      obtain ⟨e⟩ : Nonempty ((C ⊕ D) ↪ N) :=
        Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_sum] using hcd)
      let ex : A ⊕ B → M := Sum.elim (fun a => u a) (fun b => v b)
      refine ⟨ex, e, ?_⟩
      exact decoderOfSeparation ex e u.injective v.injective
        (e.injective.comp Sum.inl_injective) (e.injective.comp Sum.inr_injective)
        (Or.inr (fun _ _ h => Sum.inl_ne_inr (e.injective h)))

end InformationTheory
