/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

/-!
# Word alignment of a subtoken sequence

Word occurrences own complete blocks of token positions. Repeating labels on those blocks
turns token Hamming distance into a word disagreement count weighted by block size.
-/

namespace Cslib.MachineLearning.Tokenization

/-- **Identify the scored word at a token position.** An absent token identity or an identity
not in the scored collection has no owner. Otherwise invert the word-identity map; for an
injective map this recovers the unique scored occurrence, not the word's text.

Source: Hugging Face Transformers v4.46.0, [tokenizer reference, `word_ids` and `sequence_ids`](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer#transformers.BatchEncoding.word_ids),
for the token-to-word and token-to-sequence mappings. Restricting to scored keys is done here. -/
public noncomputable def scoredOwner {W K : Type*} (a : W → K) (token : Option K) :
    Option W := token.bind (Function.partialInv a)

/-- **The scored owner recovers the exact occurrence.** For distinct scored identities, a
position belongs to word $w$ exactly when its token identity is the identity of $w$.

Source: Hugging Face Transformers v4.46.0, [tokenizer reference, `word_ids` and `sequence_ids`](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer#transformers.BatchEncoding.sequence_ids),
for the paired identity. The equivalence is the inverse-map property proved here. -/
public theorem scoredOwner_eq_some {W K : Type*} (a : W → K)
    (ha : Function.Injective a)
    (u : Option K) (w : W) : scoredOwner a u = some w ↔ u = some (a w) := by
  cases u with
  | none => simp [scoredOwner]
  | some x => simpa [scoredOwner, eq_comm] using ha.isPartialInv w x

/-- **The complete token block of a scored word.** This fiber contains every token with the
given owner, including continuation pieces. Tokens with no scored owner lie outside all blocks.

Source: Hugging Face Transformers v4.46.0, [tokenizer reference, `word_ids`](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer#transformers.BatchEncoding.word_ids),
for multiple positions mapping to the same word. -/
@[expose] public def wordBlock {I W : Type*} [Fintype I] [DecidableEq W] (owner : I → Option W)
    (w : W) : Finset I := Finset.univ.filter fun i => owner i = some w

private theorem block_mem {I W : Type*} [Fintype I] [DecidableEq W] (o : I → Option W) (w : W)
    (i : I) : i ∈ wordBlock o w ↔ o i = some w := by simp [wordBlock]

/-- **Word alignment of a subtoken sequence.** The function `u` describes the whole,
untruncated tokenization: `i : Fin m` denotes position `i.val + 1`. Its identities are
pairs of a sequence index (zero or one) and a zero-based local word index; `none` denotes
special or padding positions. The scored input word occurrences have identities
`inputWords`; `inputToGold` is their bijection with the scored gold word occurrences,
indexed in reading order by `Fin n`. The identity `a k` belongs to gold occurrence `k`,
and `hcorrespondence` verifies the occurrence correspondence. Word text is not an identity.
There is at least one scored word, and the identities `a` are distinct and never absent.

Assume each scored identity occurs and every token of a word precedes every token of the
next scored word. Construct the complete blocks `B` and first-subtoken positions `f`.
Block membership is exactly equality with the scored identity, every block is nonempty,
adjacent blocks satisfy `max B k < min B (k + 1)`, and `f k` is the block minimum.
A position belongs to the union of the blocks exactly when it has a scored word identity.
This includes every continuation piece of each scored word.

Sources: Hugging Face Transformers v4.46.0, *Tokenizer reference*, `BatchEncoding.word_ids`,
`sequence_ids`, `word_to_tokens`, `is_split_into_words`, and `pad_token`,
https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer;
J. Devlin et al., *BERT: Pre-training of Deep Bidirectional Transformers for Language
Understanding*, §3, “Input/Output Representations”, and Figure 2,
https://aclanthology.org/N19-1423.pdf. -/
public noncomputable def wordAlignment {m n : ℕ} (hn : 1 ≤ n)
    (u : Fin m → Option (Fin 2 × ℕ)) (inputWords a : Fin n → Fin 2 × ℕ)
    (inputToGold : Fin n ≃ Fin n)
    (hcorrespondence : ∀ k, inputWords k = a (inputToGold k))
    (ha : Function.Injective a)
    (h_nonempty : ∀ k, ∃ i, u i = some (a k))
    (h_order : ∀ (k l : Fin n), k.val + 1 = l.val →
      ∀ (i j : Fin m), u i = some (a k) → u j = some (a l) → i < j) :
    {alignment : (Fin n → Finset (Fin m)) × (Fin n → Fin m) //
      (∀ k i, i ∈ alignment.1 k ↔ u i = some (a k)) ∧
      ∃ hB : ∀ k, (alignment.1 k).Nonempty,
        (∀ (k l : Fin n), k.val + 1 = l.val →
          (alignment.1 k).max' (hB k) < (alignment.1 l).min' (hB l)) ∧
        (∀ k, alignment.2 k = (alignment.1 k).min' (hB k)) ∧
        (∀ i, (∃ k, i ∈ alignment.1 k) ↔ ∃ k, u i = some (a k))} := by
  cases n
  · exact False.elim (Nat.not_succ_le_zero _ hn)
  let ids := inputWords ∘ inputToGold.symm
  have eq : ids = a := funext fun k => by simpa [ids] using hcorrespondence (inputToGold.symm k)
  let owner i := scoredOwner ids (u i)
  let B := wordBlock owner
  have mem (k i) : i ∈ B k ↔ u i = some (a k) := by
    rw [block_mem]; dsimp only [owner]; rw [eq]; exact scoredOwner_eq_some _ ha _ _
  have ne (k) : (B k).Nonempty := by
    obtain ⟨i, hi⟩ := h_nonempty k
    exact ⟨i, (mem k i).mpr hi⟩
  refine ⟨(B, fun k => (B k).min' (ne k)), mem, ne, ?_, fun _ => rfl, ?_⟩
  · intro k l next
    exact h_order k l next _ _ ((mem k _).mp ((B k).max'_mem _)) ((mem l _).mp ((B l).min'_mem _))
  · intro i; simp only [mem]

/-- **Repeat word labels on their scored token blocks.** Each position receives its owner's
label; unscored positions, including special tokens, receive `none`. This describes a repeated
labeling, not a claim that a token classifier makes identical predictions on a word's pieces.

Source: Hugging Face Transformers v4.46.0, [tokenizer reference, `word_ids`](https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer#transformers.BatchEncoding.word_ids),
for the owner map. Pulling labels back along this map is the construction here. -/
@[expose] public def repeatWordLabels {I W L : Type*} (owner : I → Option W) (f : W → L)
    (i : I) : Option L := (owner i).map f

/-- **Token disagreements between repeated labelings are word disagreements weighted by size.**
For finite position and word sets, a changed word label contributes once for each of its
subtokens, and an unchanged label contributes nothing. Unscored positions do not affect this
distance.

Source: Guruswami, Rudra and Sudan, [*Essential Coding Theory*, §1.4, p. 11](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf#page=23),
for the threefold repetition example. The unequal-block formula is derived here. -/
public theorem hammingDist_repeatWordLabels {I W L : Type*} [Fintype I] [Fintype W]
    [DecidableEq W] [DecidableEq L] (o : I → Option W) (f g : W → L) :
    hammingDist (repeatWordLabels o f) (repeatWordLabels o g) =
      ∑ w : W with f w ≠ g w, (wordBlock o w).card := by
  classical
  let D := (Finset.univ : Finset W).filter fun w => f w ≠ g w
  have sum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset I)
    (D.map Function.Embedding.some) o
  rw [Finset.sum_map] at sum
  change _ = ∑ w ∈ D, (wordBlock o w).card
  refine Eq.trans ?_ sum.symm
  unfold hammingDist
  apply congrArg Finset.card; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : o i <;> simp [repeatWordLabels, h, D]

private theorem block_lower {I W L : Type*} [Fintype I] [Finite W] [DecidableEq W] [DecidableEq L]
    (o : I → Option W) {f g : W → L} (h : f ≠ g) {d : ℕ} (lo : ∀ w, d ≤ (wordBlock o w).card) :
    d ≤ hammingDist (repeatWordLabels o f) (repeatWordLabels o g) := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ g w := by
    by_contra! eq; exact h (funext eq)
  rw [hammingDist_repeatWordLabels]
  have mem : w ∈ Finset.univ.filter (fun v => f v ≠ g v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  exact (lo w).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (wordBlock o v).card) mem)

/-- **The shortest block gives the exact minimum token distance.** For finite position and word
sets,
with a nonempty word set and at least two labels, take a word of smallest block size. Its size is
the
least distance over distinct word labelings after repeating their labels. It is attained by
changing only that word. Missing words give distance zero, so coverage matters.

Source: Guruswami, Rudra and Sudan, [§1.4, p. 11](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf#page=23),
for the distance of the threefold repetition code. Unequal and missing blocks are treated here. -/
public theorem isLeast_repeatWordLabels_distance {I W L : Type*} [Fintype I] [Finite W]
    [Nonempty W] [DecidableEq W] [DecidableEq L] [Nontrivial L] (o : I → Option W) :
    ∃ w : W, (∀ v, (wordBlock o w).card ≤ (wordBlock o v).card) ∧
      IsLeast {d : ℕ | ∃ f g : W → L, f ≠ g ∧
        hammingDist (repeatWordLabels o f) (repeatWordLabels o g) = d} (wordBlock o w).card := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ (fun v => (wordBlock o v).card)
    Finset.univ_nonempty
  have lo (v) := hw v (Finset.mem_univ v)
  refine ⟨w, lo, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne L
    let f (_ : W) := a
    let g (v : W) := if v = w then b else a
    have ne : f ≠ g := fun eq => hab (by simpa [f, g] using congrFun eq w)
    refine ⟨f, g, ne, ?_⟩
    rw [hammingDist_repeatWordLabels]
    have sub : Finset.univ.filter (fun v => f v ≠ g v) = {w} := by
      ext v; by_cases e : v = w <;> simp [f, g, e, hab]
    rw [sub, Finset.sum_singleton]
  · rintro d ⟨f, g, ne, rfl⟩; exact block_lower o ne lo

/-- **Uniqueness below half the smallest block size.** For finite position and word sets,
if every scored block has more than $2r$ positions, a received token labeling can lie within
Hamming distance $r$ of the repeated
labels of at most one word labeling. No hypothesis on the received unscored positions is needed.

Source: Guruswami, Rudra and Sudan, [§1.4, Proposition 1.4.2 and Remark 1.4.3](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf#page=23),
for distance and error correction. The sufficient condition here uses alignment block sizes. -/
public theorem eq_of_repeatWordLabels_close {I W L : Type*} [Fintype I] [Finite W]
    [DecidableEq W] [DecidableEq L] (o : I → Option W) {f g : W → L} (received : I → Option L)
    (r : ℕ) (size : ∀ w, 2 * r < (wordBlock o w).card)
    (hf : hammingDist received (repeatWordLabels o f) ≤ r)
    (hg : hammingDist received (repeatWordLabels o g) ≤ r) : f = g := by
  by_contra ne
  have lo := block_lower o ne (d := 2 * r + 1) size
  have hi := hammingDist_triangle_left (repeatWordLabels o f) (repeatWordLabels o g) received
  omega

private theorem common_center {I A : Type*} [Fintype I] [DecidableEq A] (x y : I → A) (r : ℕ)
    (close : hammingDist x y ≤ 2 * r) : ∃ z : I → A, hammingDist z x ≤ r ∧ hammingDist z y ≤ r := by
  classical
  let D := Finset.univ.filter fun i => x i ≠ y i
  change D.card ≤ 2 * r at close
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq (s := D) (min_le_left D.card r)
  let z i := if i ∈ S then y i else x i
  have s₁ : Finset.univ.filter (fun i => z i ≠ x i) = S := by
    ext i
    by_cases h : i ∈ S
    · have he := (Finset.mem_filter.mp (sub h)).2
      simp [z, h, Ne.symm he]
    · simp [z, h]
  have s₂ : Finset.univ.filter (fun i => z i ≠ y i) = D \ S := by
    ext i; by_cases h : i ∈ S <;> simp [D, z, h]
  refine ⟨z, ?_, ?_⟩
  · rw [hammingDist, s₁, card]; exact min_le_right _ _
  · rw [hammingDist, s₂, Finset.card_sdiff_of_subset sub, card]; omega

/-- **The half-block decoding threshold is sharp.** For finite position and word sets
and at least two labels, every received token labeling is within radius $r$ of the
repetitions of at most one original word labeling if and only if
each scored block has more than $2r$ positions. At or below this threshold, a change of one
smallest block can be split between two labelings to give an ambiguous received labeling.

Source: Guruswami, Rudra and Sudan, [§1.4, Proposition 1.4.2 and Remark 1.4.3](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf#page=23),
for the sharp correction threshold. The even-distance case is also posed as Exercise 1.6;
the proof here includes missing blocks and label sets that need not be finite. -/
public theorem unique_recovery_iff_block_size {I W L : Type*} [Fintype I] [Finite W]
    [DecidableEq W] [DecidableEq L] [Nontrivial L] (o : I → Option W) (r : ℕ) :
    (∀ (z : I → Option L) (f g : W → L), hammingDist z (repeatWordLabels o f) ≤ r →
      hammingDist z (repeatWordLabels o g) ≤ r → f = g) ↔ ∀ w, 2 * r < (wordBlock o w).card := by
  constructor
  · intro unique v
    let : Nonempty W := ⟨v⟩
    obtain ⟨w, minW, ⟨f, g, ne, eq⟩, _⟩ := isLeast_repeatWordLabels_distance (L := L) o
    by_contra! small
    have close := eq.le.trans ((minW v).trans small)
    obtain ⟨z, hf, hg⟩ := common_center _ _ r close
    exact ne (unique z f g hf hg)
  · intro size z f g
    exact eq_of_repeatWordLabels_close o z r size

end Cslib.MachineLearning.Tokenization
