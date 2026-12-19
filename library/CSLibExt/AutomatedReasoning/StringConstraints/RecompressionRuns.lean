/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.RecompressionSoundness
public import Mathlib.Logic.Relation

/-!
# Runs of recompression operations

Word occurrences, pairwise-disjoint occurrences, single recompression steps on packaged
equations (`EqPack`) and finite runs of them, over the operations of
`RecompressionSoundness`: variable wrapping, replacement of a variable by a word, word, pair
and block compression. Every operation clause and every finite run is sound
(`recompression_sound`); for distinct letters `a ≠ b`, occurrences of `[a, b]` are pairwise
disjoint.

## References

- Artur Jeż, *Recompression: a simple and powerful technique for word equations*,
  J. ACM 63(1), Article 4, 2016, Lemma 3 and the soundness part of Lemma 4.
  https://arxiv.org/abs/1203.3705v3
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.AutomatedReasoning.StringConstraints

/-- An occurrence of the word `w` in a pattern at position `i`: the `|w|`
symbols starting at `i` are exactly the letters of `w`. Variables never match
letters. -/
public def wordOccursAt {α V : Type*} (w : List α) (s : List (α ⊕ V))
    (i : ℕ) : Prop :=
  (s.drop i).take w.length = w.map Sum.inl

/-- All occurrences of `w` in the pattern are pairwise disjoint: any two
distinct occurrence positions are at least `|w|` apart, so no two occurrences
overlap. -/
public def pairwiseDisjointOccurrences {α V : Type*} (w : List α)
    (s : List (α ⊕ V)) : Prop :=
  ∀ i j, wordOccursAt w s i → wordOccursAt w s j → i ≠ j →
    i + w.length ≤ j ∨ j + w.length ≤ i

/-- A word equation packaged with its alphabet type, so that runs can change
the alphabet at each step while keeping the variables fixed. -/
public def EqPack (V : Type v) := Σ α : Type u, WordEq α V

/-- A single recompression step between packaged equations: wrapping a variable,
word compression, replacing a variable by a word, block compression, or pair
compression. Each constructor carries the side conditions of the corresponding
soundness clause. -/
public inductive RecompStep (V : Type v) : EqPack V → EqPack V → Prop where
  | wrap {α : Type u} [DecidableEq V] (e : WordEq α V) (X : V) (w v : List α) :
      RecompStep V ⟨α, e⟩ ⟨α, e.wrapVariable X w v⟩
  | compressWord {α : Type u} [DecidableEq α] (e : WordEq α V) (w : List α)
      (hne : w ≠ []) (hl : pairwiseDisjointOccurrences w e.lhs)
      (hr : pairwiseDisjointOccurrences w e.rhs) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ Unit, e.compressWith (wordPrefixCompression w)⟩
  | replaceVar {α : Type u} [DecidableEq V] (e : WordEq α V) (X : V)
      (w : List α) :
      RecompStep V ⟨α, e⟩ ⟨α, e.replaceVariable X (w.map Sum.inl)⟩
  | compressBlocks {α : Type u} [DecidableEq α] (e : WordEq α V) (a : α) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ ℕ, e.compressWith (blockPrefixCompression a)⟩
  | compressPair {α : Type u} [DecidableEq α] (e : WordEq α V) (a b : α)
      (h : a ≠ b) :
      RecompStep V ⟨α, e⟩ ⟨α ⊕ Unit, e.compressWith (wordPrefixCompression [a, b])⟩

/-- A finite run of recompression steps: the reflexive-transitive closure of
single steps, so runs may be empty and may change the alphabet at each step. -/
public def RecompRun (V : Type v) (p q : EqPack V) : Prop :=
  Relation.ReflTransGen (RecompStep V) p q

private theorem occurs_pair {α V : Type*} {a b : α} {s : List (α ⊕ V)} {i : ℕ}
    (h : wordOccursAt [a, b] s i) : s[i]? = some (.inl a) ∧ s[i + 1]? = some (.inl b) := by
  unfold wordOccursAt at h
  have h0 := congrArg (·[0]?) h
  have h1 := congrArg (·[1]?) h
  simp only [List.getElem?_take, List.getElem?_drop] at h0 h1
  simpa using And.intro h0 h1

private theorem pairwiseDisjointOccurrences_pair {α V : Type*} {a b : α} (hab : a ≠ b)
    (s : List (α ⊕ V)) : pairwiseDisjointOccurrences [a, b] s := by
  intro i j hi hj hij
  obtain ⟨hi0, hi1⟩ := occurs_pair hi
  obtain ⟨hj0, hj1⟩ := occurs_pair hj
  show i + 2 ≤ j ∨ j + 2 ≤ i
  by_contra hc
  rcases (by omega : j = i + 1 ∨ i = j + 1) with rfl | rfl
  · rw [hi1] at hj0
    exact hab (Sum.inl_injective (Option.some_injective _ hj0)).symm
  · rw [hj1] at hi0
    exact hab (Sum.inl_injective (Option.some_injective _ hi0)).symm

private theorem recompStep_sound {V : Type v} {p q : EqPack V} (h : RecompStep V p q) :
    WordEq.SoundReduction p.2 q.2 := by
  cases h with
  | wrap e X w v => exact WordEq.wrapVariable_sound e X w v
  | compressWord e w _ _ _ => exact WordEq.compressWord_sound e w
  | replaceVar e X w => exact WordEq.replaceVariableByWord_sound e X w
  | compressBlocks e a => exact WordEq.compressBlocks_sound e a
  | compressPair e a b _ => exact WordEq.compressPair_sound e a b

private theorem recompRun_sound {V : Type v} {p q : EqPack V} (h : RecompRun V p q) :
    WordEq.SoundReduction p.2 q.2 := by
  induction h with
  | refl => exact fun h => h
  | tail _ hst ih => exact ih.trans (recompStep_sound hst)

/-- **Soundness of recompression operations.** Let `U = V` be a word equation
over letters `Γ` and variables `𝓧`, with solutions taking values in `Γ*`. Each
of the following operations produces an equation `U' = V'` over letters `Γ'`
such that, if `U' = V'` has a solution with values in `Γ'*`, then `U = V` has a
solution with values in `Γ*`: wrapping every occurrence of a variable `X` by
`wXv` (`WordEq.wrapVariable`); replacing all occurrences of a nonempty word `w`
whose occurrences are pairwise disjoint by a fresh letter
(`WordEq.compressWith (wordPrefixCompression w)`); replacing every occurrence of a
variable `X` by a word (`WordEq.replaceVariable`); block compression of a letter,
replacing every maximal block `a^ℓ` of explicit letters by a fresh letter
depending only on `ℓ` (`WordEq.compressWith (blockPrefixCompression a)`); and pair
compression of distinct letters, the case `w = ab` of word compression, whose
occurrences are pairwise disjoint. Every finite run of these operations is
sound, so every nondeterministic procedure built from them is sound, whatever its
guesses.
Source: Artur Jeż, "Recompression: a simple and powerful technique for word
equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3;
published in Journal of the ACM 63(1), Article 4 (2016),
https://doi.org/10.1145/2743014, Lemma 3 and the soundness part of Lemma 4, for
the operation clauses. -/
public theorem recompression_sound {α : Type u} {V : Type v} [DecidableEq α]
    [DecidableEq V] (e : WordEq α V) :
    (∀ (X : V) (w v : List α), WordEq.SoundReduction e (e.wrapVariable X w v)) ∧
      (∀ (w : List α), w ≠ [] →
        pairwiseDisjointOccurrences w e.lhs → pairwiseDisjointOccurrences w e.rhs →
        WordEq.SoundReduction e (e.compressWith (wordPrefixCompression w))) ∧
      (∀ (X : V) (w : List α), WordEq.SoundReduction e (e.replaceVariable X (w.map Sum.inl))) ∧
      (∀ (a : α), WordEq.SoundReduction e (e.compressWith (blockPrefixCompression a))) ∧
      (∀ (a b : α), a ≠ b →
        pairwiseDisjointOccurrences [a, b] e.lhs ∧
          pairwiseDisjointOccurrences [a, b] e.rhs ∧
          WordEq.SoundReduction e (e.compressWith (wordPrefixCompression [a, b]))) ∧
      ∀ {β : Type u} (f : WordEq β V),
        RecompRun V ⟨α, e⟩ ⟨β, f⟩ → WordEq.SoundReduction e f :=
  ⟨fun X w v => WordEq.wrapVariable_sound e X w v,
    fun w _ _ _ => WordEq.compressWord_sound e w,
    fun X w => WordEq.replaceVariableByWord_sound e X w,
    fun a => WordEq.compressBlocks_sound e a,
    fun a b hab => ⟨pairwiseDisjointOccurrences_pair hab _,
      pairwiseDisjointOccurrences_pair hab _, WordEq.compressPair_sound e a b⟩,
    fun _ h => recompRun_sound h⟩

end Cslib.AutomatedReasoning.StringConstraints
