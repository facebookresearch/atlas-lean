/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Relation
public import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Infix

/-!
# EXTERNAL MACRO DATA COMPRESSION belongs to NP

This module proves `externalMacroDataCompression_mem_NP`: problem [SR22] EXTERNAL MACRO DATA
COMPRESSION of M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness*, W. H. Freeman (1979), p. 231 (not read; unverified), belongs to NP. See also
J. A. Storer and T. G. Szymanski, *Data compression via textual substitution*, Journal of the ACM
29 (1982), 928-951, doi:10.1145/322344.322346 (not read; unverified).

INSTANCE: an alphabet `Σ = {0, …, k - 1}`, a string `s ∈ Σ*`, a pointer cost `h ∈ Z⁺`, and a bound
`B ∈ Z⁺`. QUESTION: are there a dictionary string `D` and a compressed string `C` over `Σ` and the
pointers `p₁, …, p_|s|` with `|D| + |C| + (h - 1) · (pointer occurrences in D and C) ≤ B`, and
substrings of `D` for the pointers, such that repeated replacement of pointers leads from `C` to
`s`?

A derivation of `s` from `C` and `D` assigns to every symbol used its expansion. The nonempty
expansions of the symbols of `C` partition `s`, and the nonempty expansions of the symbols of `D`
form a list of dictionary words. Every word of length greater than one in either list is the
concatenation of at least two consecutive dictionary words: follow single-child expansions down
the finite derivation until they branch. Discarding the dictionary words that are not substrings
of `s` keeps this property, so the two lists constructed this way consist of substrings of `s`.
Each letter costs `1` and each longer word costs `h ≥ 1`. If the total cost is below `|s|`,
there are enough pointer indices for all the words. Rebuilding a compression then works by
induction on word length, since each child of a branching expansion is strictly shorter.

A well-formed instance with `B ≥ |s|` admits the literal compression `C = s` with empty dictionary.
Thus every yes-instance has a certificate consisting of at most `|s|` words across the two lists,
each a substring of `s`. The verifier sums the word costs and checks the expansions by searching
contiguous blocks of dictionary words.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Helpers

open Relation Cslib.Complexity.PolyTimeKit

private abbrev Words := List (List ℕ)

/-- `w` is a letter or the concatenation of at least two consecutive words of `D`. -/
private def Derivable (D : Words) (w : List ℕ) : Prop :=
  w.length = 1 ∨ ∃ M : Words, M <:+: D ∧ 1 < M.length ∧ M.flatten = w

private def weight (h : ℕ) (w : List ℕ) : ℕ := if w.length = 1 then 1 else h

private def total (h : ℕ) (W : Words) : ℕ := (W.map (weight h)).sum

private def Good (D W : Words) : Prop := ∀ w ∈ W, w ≠ [] ∧ Derivable D w

private theorem total_cons (h : ℕ) (w : List ℕ) (W : Words) :
    total h (w :: W) = weight h w + total h W := by
  simp [total]

private theorem total_append (h : ℕ) (V W : Words) :
    total h (V ++ W) = total h V + total h W := by
  simp [total]

private theorem length_le_total {h : ℕ} (hh : 1 ≤ h) (W : Words) : W.length ≤ total h W := by
  induction W with
  | nil => exact le_rfl
  | cons w W ih =>
    rw [total_cons, List.length_cons]
    have : 1 ≤ weight h w := by unfold weight; split <;> omega
    omega

private theorem total_filter_le (h : ℕ) (P : List ℕ → Bool) (W : Words) :
    total h (W.filter P) ≤ total h W := by
  induction W with
  | nil => exact le_rfl
  | cons w W ih =>
    rw [List.filter_cons]
    split <;> simp only [total_cons] <;> omega

/-! ### Expansions along a derivation -/

private inductive Unfolds (σ : ℕ → List MacroSymbol) : MacroSymbol → List ℕ → Prop
  | letter (a : ℕ) : Unfolds σ (.inl a) [a]
  | pointer (p : ℕ) (f : MacroSymbol → List ℕ) (hf : ∀ c ∈ σ p, Unfolds σ c (f c)) :
      Unfolds σ (.inr p) ((σ p).flatMap f)

private theorem Unfolds.unique {σ : ℕ → List MacroSymbol} {c : MacroSymbol} {w v : List ℕ}
    (hw : Unfolds σ c w) (hv : Unfolds σ c v) : w = v := by
  induction hw generalizing v with
  | letter => cases hv; rfl
  | pointer p f _ ih =>
    cases hv with
    | pointer _ g hg => exact List.flatMap_congr fun b hb => ih b hb (hg b hb)

private noncomputable def yieldOf (σ : ℕ → List MacroSymbol) (c : MacroSymbol) : List ℕ := by
  classical
  exact if h : ∃ w, Unfolds σ c w then h.choose else []

private theorem yieldOf_eq {σ : ℕ → List MacroSymbol} {c : MacroSymbol} {w : List ℕ}
    (hw : Unfolds σ c w) : yieldOf σ c = w := by
  have h : ∃ v, Unfolds σ c v := ⟨w, hw⟩
  rw [yieldOf, dite_eq_left h]
  exact h.choose_spec.unique hw

private theorem unfolds_yieldOf {σ : ℕ → List MacroSymbol} {c : MacroSymbol}
    (hc : yieldOf σ c ≠ []) : Unfolds σ c (yieldOf σ c) := by
  by_cases h : ∃ v, Unfolds σ c v
  · obtain ⟨v, hv⟩ := h
    rw [yieldOf_eq hv]
    exact hv
  · exact (hc (by rw [yieldOf, dite_eq_right h])).elim

private theorem yields_of_derives {σ : ℕ → List MacroSymbol} {C : List MacroSymbol}
    {s : List ℕ} (hr : ReflTransGen (ReplaceStep σ) C (s.map Sum.inl)) :
    (∀ a ∈ C, Unfolds σ a (yieldOf σ a)) ∧ C.flatMap (yieldOf σ) = s := by
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    have hl (b : ℕ) : yieldOf σ (.inl b) = [b] := yieldOf_eq (.letter b)
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      rw [hl]
      exact .letter b
    · induction s with
      | nil => rfl
      | cons b s ih => rw [List.map_cons, List.flatMap_cons, hl, ih, List.singleton_append]
  | head step _ ih =>
    obtain ⟨x, y, p, rfl, rfl⟩ := step
    obtain ⟨hall, he⟩ := ih
    have hp : Unfolds σ (.inr p) ((σ p).flatMap (yieldOf σ)) :=
      .pointer p _ fun a ha => hall a (by simp [ha])
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · exact hall a (by simp [ha])
      · rw [yieldOf_eq hp]
        exact hp
      · exact hall a (by simp [ha])
    · rw [← he]
      simp only [List.flatMap_append, List.flatMap_cons, yieldOf_eq hp, List.append_assoc]

private noncomputable def pieces (σ : ℕ → List MacroSymbol) (L : List MacroSymbol) : Words :=
  L.flatMap fun a => if yieldOf σ a = [] then [] else [yieldOf σ a]

private theorem mem_pieces {σ : ℕ → List MacroSymbol} {L : List MacroSymbol} {w : List ℕ} :
    w ∈ pieces σ L ↔ ∃ a ∈ L, yieldOf σ a ≠ [] ∧ w = yieldOf σ a := by
  simp only [pieces, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hw⟩
    split at hw
    · simp at hw
    · exact ⟨a, ha, by assumption, List.mem_singleton.mp hw⟩
  · rintro ⟨a, ha, hne, rfl⟩
    exact ⟨a, ha, by simp [hne]⟩

private theorem flatten_pieces (σ : ℕ → List MacroSymbol) (L : List MacroSymbol) :
    (pieces σ L).flatten = L.flatMap (yieldOf σ) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [pieces, List.flatMap_cons, List.flatten_append] at ih ⊢
    rw [ih]
    split <;> simp_all

private theorem total_pieces {h : ℕ} (hh : 1 ≤ h) (σ : ℕ → List MacroSymbol)
    (L : List MacroSymbol) : total h (pieces σ L) ≤ L.length + (h - 1) * pointerCount L := by
  induction L with
  | nil => simp [pieces, total]
  | cons a L ih =>
    have he : pieces σ (a :: L) =
        (if yieldOf σ a = [] then [] else [yieldOf σ a]) ++ pieces σ L := rfl
    rw [he, total_append, List.length_cons]
    unfold pointerCount at ih ⊢
    rw [List.countP_cons, Nat.mul_add]
    cases a with
    | inl b =>
      rw [yieldOf_eq (.letter b)]
      simp only [reduceCtorEq, ↓reduceIte, total_cons, weight, List.length_singleton,
        Sum.isRight_inl, Bool.false_eq_true, Nat.mul_zero]
      simp only [total, List.map_nil, List.sum_nil] at ih ⊢
      omega
    | inr p =>
      have hle : total h (if yieldOf σ (.inr p) = [] then [] else [yieldOf σ (.inr p)]) ≤ h := by
        split
        · simp [total]
        · simp only [total_cons, weight]
          split
          · simp only [total, List.map_nil, List.sum_nil]
            omega
          · simp [total]
      simp only [Sum.isRight_inr, ↓reduceIte, Nat.mul_one]
      omega

private theorem derivable_of_unfolds {k m : ℕ} {σ : ℕ → List MacroSymbol}
    {D : List MacroSymbol} (hD : IsOver k m D) (hσ : ∀ p < m, σ p <:+: D) {c : MacroSymbol}
    {w : List ℕ} (hu : Unfolds σ c w) (hc : Sum.elim (· < k) (· < m) c) (hw : w ≠ []) :
    Derivable (pieces σ D) w := by
  induction hu with
  | letter => exact Or.inl rfl
  | pointer p f hf ih =>
    have hin := hσ p hc
    have he : (pieces σ (σ p)).flatten = (σ p).flatMap f := by
      rw [flatten_pieces]
      exact List.flatMap_congr fun b hb => yieldOf_eq (hf b hb)
    rcases hM : pieces σ (σ p) with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hM] at he
      exact (hw he.symm).elim
    · have ha : a ∈ pieces σ (σ p) := by simp [hM]
      obtain ⟨b, hb, hne, rfl⟩ := mem_pieces.mp ha
      rw [hM, List.flatten_singleton, yieldOf_eq (hf b hb)] at he
      rw [← he] at hw ⊢
      exact ih b hb (hD b (hin.subset hb)) hw
    · have hsub : pieces σ (σ p) <:+: pieces σ D := hin.flatMap _
      rw [hM] at he hsub
      exact Or.inr ⟨_, hsub, by simp, he⟩

private theorem derivable_filter {D : Words} {w s : List ℕ} (hd : Derivable D w)
    (hw : w <:+: s) : Derivable (D.filter fun v => decide (v <:+: s)) w := by
  rcases hd with hd | ⟨M, ⟨a, b, rfl⟩, hl, rfl⟩
  · exact Or.inl hd
  · refine Or.inr ⟨M, ⟨a.filter fun v => decide (v <:+: s),
      b.filter fun v => decide (v <:+: s), ?_⟩, hl, rfl⟩
    have hM : M.filter (fun v => decide (v <:+: s)) = M := List.filter_eq_self.mpr fun v hv =>
      decide_eq_true ((List.infix_of_mem_flatten hv).trans hw)
    rw [List.filter_append, List.filter_append, hM]

/-- The normal form of a compression: dictionary words `Dp` that are substrings of `s` and a
partition `Cp` of `s`, all derivable from `Dp`, of total cost at most `B`. -/
private theorem normal_form {k h B : ℕ} {s : List ℕ} (hh : 1 ≤ h) (hf : Compresses k s h B) :
    ∃ Dp Cp : Words, Cp.flatten = s ∧ total h Dp + total h Cp ≤ B ∧ Good Dp (Dp ++ Cp) ∧
      ∀ w ∈ Dp, w <:+: s := by
  classical
  obtain ⟨D, C, hD, hC, hb, σ, hσ, hr⟩ := hf
  obtain ⟨hall, he⟩ := yields_of_derives hr
  have hCp : (pieces σ C).flatten = s := (flatten_pieces σ C).trans he
  refine ⟨(pieces σ D).filter fun v => decide (v <:+: s), pieces σ C, hCp, ?_, ?_, ?_⟩
  · have h1 := (total_filter_le h (fun v => decide (v <:+: s)) (pieces σ D)).trans
      (total_pieces hh σ D)
    have h2 := total_pieces hh σ C
    rw [Nat.mul_add] at hb
    omega
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨hw, hs⟩ := List.mem_filter.mp hw
      obtain ⟨a, ha, hne, rfl⟩ := mem_pieces.mp hw
      exact ⟨hne, derivable_filter (derivable_of_unfolds hD hσ (unfolds_yieldOf hne) (hD a ha)
        hne) (of_decide_eq_true hs)⟩
    · obtain ⟨a, ha, hne, rfl⟩ := mem_pieces.mp hw
      exact ⟨hne, derivable_filter (derivable_of_unfolds hD hσ (hall a ha) (hC a ha) hne)
        (hCp ▸ List.infix_of_mem_flatten hw)⟩
  · intro w hw
    exact of_decide_eq_true (List.mem_filter.mp hw).2

/-! ### Rebuilding a compression from the normal form -/

private def tag (V : Words) (w : List ℕ) : MacroSymbol :=
  if w.length = 1 then .inl (w.headD 0) else .inr (V.idxOf w)

private theorem tag_cost (V W : Words) {h : ℕ} (hh : 1 ≤ h) :
    (W.map (tag V)).length + (h - 1) * pointerCount (W.map (tag V)) = total h W := by
  induction W with
  | nil => simp [total, pointerCount]
  | cons v W ih =>
    unfold pointerCount at ih ⊢
    rw [List.map_cons, List.length_cons, List.countP_cons, Nat.mul_add, total_cons, ← ih]
    unfold tag weight
    by_cases hv : v.length = 1
    · simp only [hv, ↓reduceIte, Sum.isRight_inl, Bool.false_eq_true, Nat.mul_zero]
      omega
    · simp only [hv, ↓reduceIte, Sum.isRight_inr, Nat.mul_one]
      omega

private theorem derives_append {σ : ℕ → List MacroSymbol} {a b u v : List MacroSymbol}
    (ha : ReflTransGen (ReplaceStep σ) a u) (hb : ReflTransGen (ReplaceStep σ) b v) :
    ReflTransGen (ReplaceStep σ) (a ++ b) (u ++ v) := by
  have left : ReflTransGen (ReplaceStep σ) (a ++ b) (u ++ b) := by
    induction ha with
    | refl => exact .refl
    | tail _ st ih =>
      obtain ⟨x, y, p, rfl, rfl⟩ := st
      exact ih.tail ⟨x, y ++ b, p, by simp, by simp⟩
  refine left.trans ?_
  induction hb with
  | refl => exact .refl
  | tail _ st ih =>
    obtain ⟨x, y, p, rfl, rfl⟩ := st
    exact ih.tail ⟨u ++ x, y, p, by simp, by simp⟩

private theorem derives_words {σ : ℕ → List MacroSymbol} {V M : Words}
    (he : ∀ w ∈ M, ReflTransGen (ReplaceStep σ) [tag V w] (w.map Sum.inl)) :
    ReflTransGen (ReplaceStep σ) (M.map (tag V)) (M.flatten.map Sum.inl) := by
  induction M with
  | nil => exact .refl
  | cons w M ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, ← List.singleton_append]
    exact derives_append (he w (by simp)) (ih fun u hu => he u (by simp [hu]))

private theorem length_le_flatten {M : Words} (hne : ∀ w ∈ M, w ≠ []) :
    M.length ≤ M.flatten.length := by
  induction M with
  | nil => exact le_rfl
  | cons w M ih =>
    have h1 := ih fun u hu => hne u (by simp [hu])
    have h2 := List.length_pos_iff.mpr (hne w (by simp))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem shorter {M : Words} {u : List ℕ} (hne : ∀ w ∈ M, w ≠ []) (hl : 1 < M.length)
    (hu : u ∈ M) : u.length < M.flatten.length := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hu
  have ha := length_le_flatten (M := a) fun w hw => hne w (by simp [hw])
  have hb := length_le_flatten (M := b) fun w hw => hne w (by simp [hw])
  simp only [List.flatten_append, List.flatten_cons, List.length_append, List.length_cons] at hl ⊢
  omega

private theorem trivial_compress {k h B : ℕ} {s : List ℕ} (hs : ∀ a ∈ s, a < k)
    (hB : s.length ≤ B) : Compresses k s h B := by
  refine ⟨[], s.map Sum.inl, by simp [IsOver], ?_, ?_, fun _ => [], fun _ _ => List.nil_infix,
    .refl⟩
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact hs a ha
  · simp [pointerCount, List.countP_map, Function.comp_def, hB]

private theorem rebuild {k h B : ℕ} {s : List ℕ} {Dp Cp : Words} (hh : 1 ≤ h)
    (hs : ∀ a ∈ s, a < k) (hd : ∀ a ∈ Dp.flatten, a < k) (hc : Cp.flatten = s)
    (hcost : total h (Dp ++ Cp) ≤ B) (hB : B < s.length) (hg : Good Dp (Dp ++ Cp)) :
    Compresses k s h B := by
  classical
  have parts (v : List ℕ) : ∃ M : Words, M <:+: Dp ∧
      (v ∈ Dp ++ Cp → v.length ≠ 1 → 1 < M.length ∧ M.flatten = v) := by
    by_cases hv : v ∈ Dp ++ Cp ∧ v.length ≠ 1
    · obtain ⟨M, hm, he⟩ := (hg v hv.1).2.resolve_left hv.2
      exact ⟨M, hm, fun _ _ => he⟩
    · exact ⟨[], List.nil_infix, fun h₁ h₂ => (hv ⟨h₁, h₂⟩).elim⟩
  choose parts hp using parts
  have hlen := (length_le_total hh (Dp ++ Cp)).trans hcost
  have over (W : Words) (hW : W ⊆ Dp ++ Cp) : IsOver k s.length (W.map (tag (Dp ++ Cp))) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hw' := hW hw
    unfold tag
    split
    · have hm : w.headD 0 ∈ w := by
        cases w with
        | nil => exact ((hg [] hw').1 rfl).elim
        | cons => simp
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact hd _ (List.mem_flatten.mpr ⟨w, hw', hm⟩)
      · exact hs _ (hc ▸ List.mem_flatten.mpr ⟨w, hw', hm⟩)
    · change List.idxOf w (Dp ++ Cp) < s.length
      have := List.idxOf_lt_length_iff.mpr hw'
      omega
  let σ := fun p : ℕ => (parts ((Dp ++ Cp)[p]?.getD [])).map (tag (Dp ++ Cp))
  refine ⟨Dp.map (tag (Dp ++ Cp)), Cp.map (tag (Dp ++ Cp)), over Dp (by simp),
    over Cp (by simp), ?_, σ, fun p _ => (hp _).1.map _, ?_⟩
  · have h1 := tag_cost (Dp ++ Cp) Dp hh
    have h2 := tag_cost (Dp ++ Cp) Cp hh
    rw [total_append] at hcost
    rw [Nat.mul_add]
    omega
  have key : ∀ n, ∀ w ∈ Dp ++ Cp, w.length = n →
      ReflTransGen (ReplaceStep σ) [tag (Dp ++ Cp) w] (w.map Sum.inl) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw hn
      by_cases h1 : w.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        simp only [tag, List.length_singleton, ↓reduceIte, List.headD_cons, List.map_singleton]
        exact .refl
      obtain ⟨hlt, hfl⟩ := (hp w).2 hw h1
      have step : ReplaceStep σ [tag (Dp ++ Cp) w] ((parts w).map (tag (Dp ++ Cp))) := by
        refine ⟨[], [], (Dp ++ Cp).idxOf w, by simp [tag, h1], ?_⟩
        simp [σ, List.getElem?_idxOf hw]
      refine .head step ?_
      have hmap : w.map Sum.inl = (parts w).flatten.map (Sum.inl : ℕ → MacroSymbol) := by
        rw [hfl]
      rw [hmap]
      apply derives_words
      intro u hu
      have huD : u ∈ Dp ++ Cp := List.mem_append_left _ ((hp w).1.subset hu)
      have hne : ∀ v ∈ parts w, v ≠ [] := fun v hv =>
        (hg v (List.mem_append_left _ ((hp w).1.subset hv))).1
      have hs' := shorter hne hlt hu
      rw [hfl] at hs'
      exact ih u.length (hn ▸ hs') u huD rfl
  rw [← hc]
  exact derives_words fun w hw => key _ w (List.mem_append_right _ hw) rfl

/-! ### A verifier on the two lists of words -/

-- Enumerate a starting position and a positive block length, including the whole dictionary.
private def checkDerivable (D : Words) (w : List ℕ) : Bool :=
  decide (w.length = 1) || (List.range D.length).any fun i =>
    let rest := D.drop i
    (List.range rest.length).any fun j =>
      let M := rest.take (j + 1)
      decide (1 < M.length) && decide (M.flatten = w)

private theorem checkDerivable_iff (D : Words) (w : List ℕ) :
    checkDerivable D w = true ↔ Derivable D w := by
  simp only [checkDerivable, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Derivable]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, -, j, -, hl, he⟩
    exact ⟨_, (List.take_prefix (j + 1) (D.drop i)).isInfix.trans (List.drop_suffix i D).isInfix,
      hl, he⟩
  · rintro ⟨M, ⟨a, b, rfl⟩, hl, he⟩
    refine ⟨a.length, by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left]
    refine ⟨M.length - 1, by rw [List.length_append]; omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega), List.take_left]
    exact ⟨hl, he⟩

private def check (i : ExternalMacroDataCompressionInstance) (D C : Words) : Bool :=
  i.2.1.all (fun a => decide (a < i.1)) && decide (0 < i.2.2.1) && decide (0 < i.2.2.2) &&
    D.flatten.all (fun a => decide (a < i.1)) && decide (C.flatten = i.2.1) &&
    decide (total i.2.2.1 (D ++ C) ≤ i.2.2.2) &&
    (D ++ C).all fun w => decide (0 < w.length) && checkDerivable D w

private theorem check_iff (i : ExternalMacroDataCompressionInstance) (D C : Words) :
    check i D C = true ↔ WellFormed i ∧ (∀ a ∈ D.flatten, a < i.1) ∧ C.flatten = i.2.1 ∧
      total i.2.2.1 (D ++ C) ≤ i.2.2.2 ∧ Good D (D ++ C) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_pos_iff,
    checkDerivable_iff, WellFormed, Good, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun p : ExternalMacroDataCompressionInstance × Words × Words =>
    check p.1 p.2.1 p.2.2) := by
  unfold check checkDerivable total weight
  fun_prop

private theorem sound (i : ExternalMacroDataCompressionInstance) (z : Words × Words)
    (ha : check i z.1 z.2 = true) : WellFormed i ∧ ExternalMacroDataCompressionFeasible i := by
  obtain ⟨hw, hd, hc, hcost, hg⟩ := (check_iff ..).mp ha
  refine ⟨hw, ?_⟩
  by_cases hsB : i.2.1.length ≤ i.2.2.2
  · exact trivial_compress hw.1 hsB
  · exact rebuild hw.2.1 hw.1 hd hc hcost (lt_of_not_ge hsB) hg

private noncomputable def bound : Polynomial ℕ := 2 * (Polynomial.X * Polynomial.X) + 1

private theorem complete (i : ExternalMacroDataCompressionInstance)
    (hi : WellFormed i ∧ ExternalMacroDataCompressionFeasible i) :
    ∃ z : Words × Words, check i z.1 z.2 = true ∧
      (bitEncode z).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨k, s, h, B⟩ := i
  obtain ⟨hw, hf⟩ := hi
  have hh : 1 ≤ h := hw.2.1
  have hf' : Compresses k s h (min B s.length) := by
    rcases le_total B s.length with hle | hle
    · rw [min_eq_left hle]
      exact hf
    · rw [min_eq_right hle]
      exact trivial_compress hw.1 le_rfl
  obtain ⟨Dp, Cp, hc, hcost, hg, hinf⟩ := normal_form hh hf'
  rw [← total_append] at hcost
  refine ⟨(Dp, Cp), (check_iff ..).mpr ⟨hw, ?_, hc, hcost.trans (min_le_left _ _), hg⟩, ?_⟩
  · intro a ha
    obtain ⟨w, hw', haw⟩ := List.mem_flatten.mp ha
    exact hw.1 a ((hinf w hw').subset haw)
  -- Each word in this normal form encodes in at most as many bits as the input string.
  have hwords : ∀ w ∈ Dp ++ Cp, (bitEncode w).length ≤ (bitEncode s).length := by
    intro w hw'
    apply length_bitEncode_sublist
    rcases List.mem_append.mp hw' with hd | hc'
    · exact (hinf w hd).sublist
    · exact (hc ▸ List.infix_of_mem_flatten hc' : w <:+: s).sublist
  have hs : 2 * (bitEncode s).length + 1 ≤ (bitEncode (k, s, h, B)).length := by
    simp only [length_bitEncode_prod]
    omega
  have hlen := (length_le_total hh (Dp ++ Cp)).trans (hcost.trans (min_le_right _ _))
  have hcount := hlen.trans (length_le_length_bitEncode s)
  have henc : (bitEncode (Dp ++ Cp)).length ≤
      (bitEncode (k, s, h, B)).length * (bitEncode (k, s, h, B)).length :=
    (length_bitEncode_list_le hwords).trans (Nat.mul_le_mul (by omega) hs)
  rw [PolyRaw.encode_append, List.length_append] at henc
  rw [length_bitEncode_prod]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

end Helpers

/-- **EXTERNAL MACRO DATA COMPRESSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem externalMacroDataCompression_mem_NP :
    externalMacroDataCompressionDec ∈ Cslib.Complexity.NP := by
  have words := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have words' := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ExternalMacroDataCompressionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod words words) (polyDecodable_prod words' words') ?_ polyCheck sound bound
    complete
  intro x
  cases hx : bitDecode (α := ExternalMacroDataCompressionInstance) x <;>
    simp [externalMacroDataCompressionDec, hx]

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
