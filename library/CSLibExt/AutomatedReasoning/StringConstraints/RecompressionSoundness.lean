/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations

/-!
# Sound operations on ordinary word equations

Variable wrapping and replacement pull a solution back by updating one variable. Compression
uses a disjoint alphabet of fresh tags, each of which expands to a specified word of old
letters. Any pair of compressed sides whose expansions are the original sides is sound;
this covers selected disjoint occurrences as well as compression of all disjoint occurrences.
The executable operations below scan explicit symbols only: variable images are not inspected.
In particular, this file does not prove completeness of recompression or a decision procedure.

## References

- Artur Jeż, *Recompression: a simple and powerful technique for word equations*,
  J. ACM 63(1), Article 4, 2016, Lemma 3 and the soundness part of Lemma 4.
  https://arxiv.org/abs/1203.3705v3, §2, PDF pp. 7–8.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints

variable {α β γ V : Type*}

private theorem evalWord_append_aux (σ : V → List α) (u v : List (α ⊕ V)) :
    evalWord σ (u ++ v) = evalWord σ u ++ evalWord σ v := by
  simp only [evalWord, List.flatMap_append]

private theorem evalWord_constants_aux (σ : V → List α) (w : List α) :
    evalWord σ (w.map Sum.inl) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a :: evalWord σ (w.map Sum.inl) = a :: w
    rw [ih]

namespace WordEq

/-- **Sound reduction of word equations.** If the reduced equation has any solution over its
alphabet, the original equation has a solution over its own alphabet. -/
def SoundReduction (original : WordEq α V) (reduced : WordEq β V) : Prop :=
  (∃ τ, reduced.Satisfies τ) → ∃ σ, original.Satisfies σ

/-- **Compose sound reductions.** A solution of the last equation gives a solution of the first. -/
theorem SoundReduction.trans {e : WordEq α V} {f : WordEq β V} {g : WordEq γ V}
    (hef : SoundReduction e f) (hfg : SoundReduction f g) : SoundReduction e g :=
  fun hg ↦ hef (hfg hg)

/-- Replace every occurrence of the specified variable on both sides by the replacement pattern. -/
def replaceVariable [DecidableEq V] (e : WordEq α V) (x : V)
    (replacement : List (α ⊕ V)) : WordEq α V :=
  let piece : α ⊕ V → List (α ⊕ V) := fun
    | .inl a => [.inl a]
    | .inr y => if y = x then replacement else [.inr y]
  ⟨e.lhs.flatMap piece, e.rhs.flatMap piece⟩

private theorem evalWord_replaceVariable_aux [DecidableEq V] (σ : V → List α) (x : V)
    (replacement w : List (α ⊕ V)) :
    evalWord σ ((replaceVariable ⟨w, []⟩ x replacement).lhs) =
      evalWord (Function.update σ x (evalWord σ replacement)) w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    let part : List (α ⊕ V) := match q with
      | .inl a => [.inl a]
      | .inr y => if y = x then replacement else [.inr y]
    change evalWord σ (part ++ (replaceVariable ⟨w, []⟩ x replacement).lhs) = _
    rw [evalWord_append_aux, ih]
    cases q with
    | inl a => rfl
    | inr y =>
      by_cases hy : y = x
      · subst y
        simp [part, evalWord]
      · simp [part, evalWord, Function.update, hy]

/-- A solution after variable replacement gives an original solution: update the variable to the
value of the replacement pattern under the reduced solution, leaving all other values unchanged. -/
theorem satisfies_of_replaceVariable [DecidableEq V] {e : WordEq α V} (x : V)
    (replacement : List (α ⊕ V)) {τ : V → List α}
    (h : (e.replaceVariable x replacement).Satisfies τ) :
    e.Satisfies (Function.update τ x (evalWord τ replacement)) := by
  change evalWord τ ((replaceVariable ⟨e.lhs, []⟩ x replacement).lhs) =
    evalWord τ ((replaceVariable ⟨e.rhs, []⟩ x replacement).lhs) at h
  simpa only [evalWord_replaceVariable_aux, Satisfies] using h

/-- Wrap each occurrence of `x` between the two constant words. -/
def wrapVariable [DecidableEq V] (e : WordEq α V) (x : V) (left right : List α) : WordEq α V :=
  e.replaceVariable x (left.map Sum.inl ++ .inr x :: right.map Sum.inl)

/-- Wrapping a variable is sound: any solution after wrapping gives a solution before wrapping. -/
theorem wrapVariable_sound [DecidableEq V] (e : WordEq α V) (x : V) (left right : List α) :
    SoundReduction e (e.wrapVariable x left right) := by
  rintro ⟨τ, h⟩
  exact ⟨_, satisfies_of_replaceVariable x _ h⟩

/-- Replacing a variable by a constant word is sound, including when the word is empty. -/
theorem replaceVariableByWord_sound [DecidableEq V] (e : WordEq α V) (x : V) (word : List α) :
    SoundReduction e (e.replaceVariable x (word.map Sum.inl)) := by
  rintro ⟨τ, h⟩
  exact ⟨_, satisfies_of_replaceVariable x _ h⟩

end WordEq

/-- Interpret an old letter as itself and a tagged fresh letter as its specified expansion. -/
def expandLetter (decode : β → List α) : α ⊕ β → List α :=
  Sum.elim (fun a ↦ [a]) decode

/-- Expand fresh letters in a pattern, leaving every variable token intact. -/
def expandPattern (decode : β → List α) (w : List ((α ⊕ β) ⊕ V)) : List (α ⊕ V) :=
  w.flatMap fun
    | .inl a => (expandLetter decode a).map Sum.inl
    | .inr x => [.inr x]

/-- Expansion of a substituted pattern agrees with substituting the expanded variable images
in the expanded pattern. -/
theorem evalWord_expandPattern (decode : β → List α) (τ : V → List (α ⊕ β))
    (w : List ((α ⊕ β) ⊕ V)) :
    evalWord (fun x ↦ (τ x).flatMap (expandLetter decode)) (expandPattern decode w) =
      (evalWord τ w).flatMap (expandLetter decode) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    let part : List (α ⊕ V) := match z with
      | .inl a => (expandLetter decode a).map Sum.inl
      | .inr x => [.inr x]
    change evalWord (fun x ↦ (τ x).flatMap (expandLetter decode))
      (part ++ expandPattern decode w) =
        (Sum.elim (fun a ↦ [a]) τ z ++ evalWord τ w).flatMap (expandLetter decode)
    rw [evalWord_append_aux, ih, List.flatMap_append]
    cases z with
    | inl a => simp [part, evalWord_constants_aux]
    | inr x => simp [part, evalWord]

namespace WordEq

/-- Compression is sound whenever expanding the reduced sides recovers the two original sides.
Any reduced solution pulls back by expanding the fresh letters in each variable image. -/
theorem soundReduction_of_expansion (decode : β → List α)
    {e : WordEq α V} {f : WordEq (α ⊕ β) V}
    (hl : expandPattern decode f.lhs = e.lhs) (hr : expandPattern decode f.rhs = e.rhs) :
    SoundReduction e f := by
  rintro ⟨τ, h⟩
  refine ⟨fun x ↦ (τ x).flatMap (expandLetter decode), ?_⟩
  change evalWord τ f.lhs = evalWord τ f.rhs at h
  unfold Satisfies
  rw [← hl, ← hr, evalWord_expandPattern, evalWord_expandPattern, h]

end WordEq

/-- A prefix compression rule returns a fresh letter and an unprocessed suffix. The fresh letter
must expand back to the explicit constant prefix that was removed. -/
structure PrefixCompression (α β V : Type*) where
  /-- Expand a fresh letter into constants. -/
  decode : β → List α
  /-- Recognize a prefix eligible to be replaced by a fresh letter. -/
  cut : List (α ⊕ V) → Option (β × List (α ⊕ V))
  /-- A successful cut removes exactly the constant word denoted by its fresh letter. -/
  cut_spec : ∀ {w t rest}, cut w = some (t, rest) → w = (decode t).map Sum.inl ++ rest

/-- Embed an uncompressed symbol in the enlarged alphabet, preserving variables. -/
def liftCompressionSymbol : α ⊕ V → (α ⊕ β) ⊕ V :=
  Sum.map Sum.inl id

/-- Scan a pattern from left to right, emitting a fresh tag at each successful cut. If the fuel
runs out, copy the rest unchanged. The public operations use the input length as fuel. -/
def compressPatternAux (rule : PrefixCompression α β V) :
    Nat → List (α ⊕ V) → List ((α ⊕ β) ⊕ V)
  | 0, w => w.map liftCompressionSymbol
  | _ + 1, [] => []
  | n + 1, a :: w =>
    match rule.cut (a :: w) with
    | some (t, rest) => .inl (.inr t) :: compressPatternAux rule n rest
    | none => liftCompressionSymbol a :: compressPatternAux rule n w

private theorem expandPattern_lift_aux (decode : β → List α) (w : List (α ⊕ V)) :
    expandPattern decode (w.map liftCompressionSymbol) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact congrArg (_ :: ·) ih

/-- Expanding the result of the prefix scan recovers the original pattern, for every fuel value. -/
theorem expandPattern_compressPatternAux (rule : PrefixCompression α β V)
    (n : Nat) (w : List (α ⊕ V)) :
    expandPattern rule.decode (compressPatternAux rule n w) = w := by
  induction n generalizing w with
  | zero => exact expandPattern_lift_aux _ _
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      unfold compressPatternAux
      split
      next t rest h =>
        change (rule.decode t).map Sum.inl ++
          expandPattern rule.decode (compressPatternAux rule n rest) = a :: w
        rw [ih]
        exact (rule.cut_spec h).symm
      next h =>
        cases a <;> exact congrArg (_ :: ·) (ih w)

namespace WordEq

/-- Apply a left-to-right prefix compression scan to both sides of an equation. -/
def compressWith (e : WordEq α V) (rule : PrefixCompression α β V) : WordEq (α ⊕ β) V :=
  ⟨compressPatternAux rule e.lhs.length e.lhs, compressPatternAux rule e.rhs.length e.rhs⟩

/-- Every prefix compression rule with an exact expansion is sound on ordinary word equations. -/
theorem compressWith_sound (e : WordEq α V) (rule : PrefixCompression α β V) :
    SoundReduction e (e.compressWith rule) :=
  soundReduction_of_expansion rule.decode (expandPattern_compressPatternAux rule _ _)
    (expandPattern_compressPatternAux rule _ _)

end WordEq

/-- Remove a specified prefix of explicit constants, if present; variables never match constants. -/
def stripConstantPrefix [DecidableEq α] : List α → List (α ⊕ V) → Option (List (α ⊕ V))
  | [], w => some w
  | a :: u, .inl b :: w => if b = a then stripConstantPrefix u w else none
  | _ :: _, _ => none

private theorem stripConstantPrefix_spec [DecidableEq α] {u : List α} {w rest : List (α ⊕ V)}
    (h : stripConstantPrefix u w = some rest) : w = u.map Sum.inl ++ rest := by
  induction u generalizing w with
  | nil => exact Option.some.inj h
  | cons a u ih =>
    cases w with
    | nil => simp [stripConstantPrefix] at h
    | cons b w =>
      cases b with
      | inr x => simp [stripConstantPrefix] at h
      | inl b =>
        by_cases hba : b = a
        · subst b
          simp only [stripConstantPrefix] at h
          exact congrArg (Sum.inl a :: ·) (ih h)
        · simp [stripConstantPrefix, hba] at h

/-- Compress occurrences of the given word to a single fresh tag. The empty word is not
compressed. Nonempty occurrences are selected from left to right without overlap. -/
def wordPrefixCompression [DecidableEq α] (word : List α) : PrefixCompression α Unit V where
  decode _ := word
  cut w := if word.isEmpty then none else (stripConstantPrefix word w).map (fun rest ↦ ((), rest))
  cut_spec := by
    intro w t rest h
    cases t
    by_cases hw : word.isEmpty
    · simp [hw] at h
    · simp only [ite_eq_right hw] at h
      cases h0 : stripConstantPrefix word w with
      | none => simp [h0] at h
      | some r =>
        have he : (((), r) : Unit × List (α ⊕ V)) = ((), rest) :=
          Option.some.inj (by simpa only [h0, Option.map_some] using h)
        obtain rfl : r = rest := (Prod.mk.inj he).2
        exact stripConstantPrefix_spec h0

/-- Peel the maximal initial run of an explicit constant. Return its length and the suffix. -/
def peelConstantRun [DecidableEq α] (a : α) : List (α ⊕ V) → Nat × List (α ⊕ V)
  | [] => (0, [])
  | .inr x :: w => (0, .inr x :: w)
  | .inl b :: w => if b = a then
      let p := peelConstantRun a w
      (p.1 + 1, p.2)
    else (0, .inl b :: w)

private theorem peelConstantRun_spec [DecidableEq α] (a : α) (w : List (α ⊕ V)) :
    w = (List.replicate (peelConstantRun a w).1 a).map Sum.inl ++ (peelConstantRun a w).2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | inr x => rfl
    | inl b =>
      by_cases hba : b = a
      · subst b
        simp only [peelConstantRun]
        exact congrArg (Sum.inl a :: ·) ih
      · simp [peelConstantRun, hba]

/-- Compress maximal blocks of an explicit letter, using disjoint fresh tags indexed by their
length. Even if a solution uses an unused tag, it expands to a well-defined word of old letters. -/
def blockPrefixCompression [DecidableEq α] (a : α) : PrefixCompression α Nat V where
  decode n := List.replicate n a
  cut w := let p := peelConstantRun a w; if p.1 = 0 then none else some p
  cut_spec := by
    intro w t rest h
    by_cases hp : (peelConstantRun a w).1 = 0
    · simp [hp] at h
    · have he : peelConstantRun a w = (t, rest) :=
        Option.some.inj (by simpa only [ite_eq_right hp] using h)
      simpa only [he] using peelConstantRun_spec a w

namespace WordEq

/-- Left-to-right compression of nonoverlapping explicit occurrences of `word` by one fresh letter
is sound: any solution of the compressed equation gives a solution of the original equation. -/
theorem compressWord_sound [DecidableEq α] (e : WordEq α V) (word : List α) :
    SoundReduction e (e.compressWith (wordPrefixCompression word)) :=
  e.compressWith_sound _

/-- Pair compression of two distinct explicit letters is sound. The same greedy soundness
argument also applies if the two letters coincide and only disjoint pairs are selected. -/
theorem compressPair_sound [DecidableEq α] (e : WordEq α V) (a b : α) :
    SoundReduction e (e.compressWith (wordPrefixCompression [a, b])) :=
  e.compressWord_sound _

/-- Replacing every maximal explicit block of the letter `a` by the fresh tag of its length is
sound. -/
theorem compressBlocks_sound [DecidableEq α] (e : WordEq α V) (a : α) :
    SoundReduction e (e.compressWith (blockPrefixCompression a)) :=
  e.compressWith_sound _

end WordEq
end Cslib.AutomatedReasoning.StringConstraints
