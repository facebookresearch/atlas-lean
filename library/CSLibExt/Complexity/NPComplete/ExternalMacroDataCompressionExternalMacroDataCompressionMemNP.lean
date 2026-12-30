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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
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
of `s` keeps this property, so all words of the certificate are substrings of `s`. Conversely,
such a pair of lists gives a dictionary and a compressed string of the same cost, since each child
of a branching expansion is strictly shorter.

When `B ≥ |s|` the instance is a yes-instance with `C = s`, so a certificate only has to cover
costs below `|s|`. The verifier checks the cost without arithmetic on the binary pointer cost `h`:
each word of length greater than one carries `h` copies of its split, so the total number of
copies is the cost.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression

section Helpers

open Relation MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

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

/-! ### Certificates -/

private abbrev Bits := List Bool
private abbrev Split := Words × Words × Words
private abbrev Cert := Words × Words × List (List Split)

private def Splits (D : Words) (v : List ℕ) (t : Split) : Prop :=
  t.1 ++ t.2.1 ++ t.2.2 = D ∧ 1 < t.2.1.length ∧ t.2.1.flatten = v

private def RowOk (h : ℕ) (D : Words) (v : List ℕ) (r : List Split) : Prop :=
  (v.length = 1 ∧ r.length = 1) ∨ (1 < v.length ∧ r.length = h ∧ ∃ t ∈ r, Splits D v t)

private def Accepts (i : ExternalMacroDataCompressionInstance) (z : Cert) : Prop :=
  (∀ a ∈ i.2.1, a < i.1) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ (∀ a ∈ z.1.flatten, a < i.1) ∧
    z.2.1.flatten = i.2.1 ∧ z.2.2.flatten.length ≤ i.2.2.2 ∧
    List.Forall₂ (RowOk i.2.2.1 z.1) (z.1 ++ z.2.1) z.2.2

private theorem rows_sound {h : ℕ} {D W : Words} {R : List (List Split)}
    (hr : List.Forall₂ (RowOk h D) W R) : total h W = R.flatten.length ∧ Good D W := by
  induction hr with
  | nil => exact ⟨rfl, fun _ hw => absurd hw List.not_mem_nil⟩
  | @cons v r W R hv _ ih =>
    have key : weight h v = r.length ∧ v ≠ [] ∧ Derivable D v := by
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2, ⟨l, m, u⟩, _, he, hl, hm⟩
      · refine ⟨by simp [weight, h1, h2], ?_, Or.inl h1⟩
        rintro rfl
        simp at h1
      · refine ⟨by rw [weight, ite_eq_right (by omega), h2], ?_, Or.inr ⟨m, ⟨l, u, he⟩, hl, hm⟩⟩
        rintro rfl
        simp at h1
    refine ⟨?_, ?_⟩
    · rw [total_cons, key.1, ih.1, List.flatten_cons, List.length_append]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact key.2
      · exact ih.2 w hw

private theorem sound {i : ExternalMacroDataCompressionInstance} {z : Cert} (ha : Accepts i z) :
    WellFormed i ∧ ExternalMacroDataCompressionFeasible i := by
  obtain ⟨k, s, h, B⟩ := i
  obtain ⟨Dp, Cp, R⟩ := z
  obtain ⟨hs, hh, hB, hd, hc, hR, hrows⟩ := ha
  dsimp only at hs hh hB hd hc hR hrows
  refine ⟨⟨hs, hh, hB⟩, ?_⟩
  obtain ⟨hcost, hg⟩ := rows_sound hrows
  change Compresses k s h B
  by_cases hsB : s.length ≤ B
  · exact trivial_compress hs hsB
  · exact rebuild hh hs hd hc (hcost ▸ hR) (by omega) hg

/-! ### Certificate length -/

private theorem enc_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem enc_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append, enc_cons, enc_cons, ih, List.append_assoc]

private theorem enc_infix {α : Type} [BitstringEncoding α] {u v : List α} (h : u <:+: v) :
    (bitEncode u).length ≤ (bitEncode v).length := by
  obtain ⟨a, b, rfl⟩ := h
  simp only [enc_append, List.length_append]
  omega

private theorem enc_words_le {W : Words} {E : ℕ} (hW : ∀ w ∈ W, (bitEncode w).length ≤ E) :
    (bitEncode W).length ≤ W.length * (2 * E + 1) := by
  induction W with
  | nil => exact Nat.zero_le _
  | cons w W ih =>
    have h1 := ih fun u hu => hW u (by simp [hu])
    have h2 := hW w (by simp)
    rw [enc_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem enc_replicate {α : Type} [BitstringEncoding α] (n : ℕ) (t : α) :
    (bitEncode (List.replicate n t)).length = n * (2 * (bitEncode t).length + 1) := by
  induction n with
  | zero => rw [List.replicate_zero, Nat.zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ, enc_cons, List.length_append, length_delimit, ih]
    ring

private theorem build_rows {h : ℕ} {D W : Words} (hh : 1 ≤ h) (hg : Good D W) :
    ∃ R : List (List Split), List.Forall₂ (RowOk h D) W R ∧
      (bitEncode R).length ≤ total h W * (8 * (bitEncode D).length + 11) := by
  induction W with
  | nil => exact ⟨[], .nil, Nat.zero_le _⟩
  | cons v W ih =>
    obtain ⟨R, hR, hb⟩ := ih fun w hw => hg w (List.mem_cons_of_mem _ hw)
    obtain ⟨hne, hv⟩ := hg v (by simp)
    obtain ⟨t, ht, hrow⟩ : ∃ t : Split, (bitEncode t).length ≤ 2 * (bitEncode D).length + 2 ∧
        RowOk h D v (List.replicate (weight h v) t) := by
      by_cases hl : v.length = 1
      · refine ⟨([], [], []), ?_, Or.inl ⟨hl, by simp [weight, hl]⟩⟩
        change (delimit [] ++ (delimit [] ++ [])).length ≤ _
        simp
      · obtain ⟨M, ⟨l, u, he⟩, hm, hfl⟩ := hv.resolve_left hl
        have hpos := List.length_pos_iff.mpr hne
        refine ⟨(l, M, u), ?_, Or.inr ⟨by omega, by simp [weight, hl], (l, M, u),
          List.mem_replicate.mpr ⟨by simp [weight, hl]; omega, rfl⟩, he, hm, hfl⟩⟩
        rw [← he, enc_pair, enc_pair, enc_append, enc_append]
        simp only [List.length_append, length_delimit]
        omega
    refine ⟨List.replicate (weight h v) t :: R, .cons hrow hR, ?_⟩
    have hw : 1 ≤ weight h v := by unfold weight; split <;> omega
    rw [enc_cons, List.length_append, length_delimit, enc_replicate, total_cons, Nat.add_mul]
    have h1 : weight h v * (2 * (bitEncode t).length + 1) ≤
        weight h v * (4 * (bitEncode D).length + 5) := Nat.mul_le_mul_left _ (by omega)
    have h2 : weight h v * (8 * (bitEncode D).length + 11) =
        2 * (weight h v * (4 * (bitEncode D).length + 5)) + weight h v := by ring
    omega

private noncomputable def bound : Polynomial ℕ :=
  4 * (Polynomial.X * (6 * Polynomial.X + 1)) + 2 +
    Polynomial.X * (8 * (Polynomial.X * (6 * Polynomial.X + 1)) + 11)

private theorem complete {i : ExternalMacroDataCompressionInstance} {x : Bits}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : ExternalMacroDataCompressionFeasible i) :
    ∃ z : Cert, (bitEncode z).length ≤ bound.eval x.length ∧ Accepts i z := by
  obtain ⟨k, s, h, B⟩ := i
  obtain ⟨hs, hh, hB⟩ := hw
  have hf' : Compresses k s h (min B s.length) := by
    rcases le_total B s.length with hle | hle
    · rw [min_eq_left hle]
      exact hf
    · rw [min_eq_right hle]
      exact trivial_compress hs le_rfl
  obtain ⟨Dp, Cp, hc, hcost, hg, hinf⟩ := normal_form hh hf'
  obtain ⟨R, hrows, hRenc⟩ := build_rows hh hg
  have htot := (rows_sound hrows).1
  rw [total_append] at htot
  have hletters : ∀ a ∈ Dp.flatten, a < k := by
    intro a ha
    obtain ⟨w, hw, haw⟩ := List.mem_flatten.mp ha
    exact hs a ((hinf w hw).subset haw)
  refine ⟨(Dp, Cp, R), ?_, hs, hh, hB, hletters, hc, ?_, hrows⟩
  swap
  · change R.flatten.length ≤ B
    have := min_le_left B s.length
    omega
  obtain ⟨a, y, rfl, _, hy⟩ := decoded_pair_parts hx
  obtain ⟨b, c, rfl, hsb, _⟩ := decoded_pair_parts hy
  have hs₁ := decoded_list_length_le hsb
  have hs₂ := decoded_list_nat_encode_length_le hsb
  generalize hn : (delimit a ++ (delimit b ++ c)).length = n
  have hbn : b.length ≤ n := by
    rw [← hn]
    simp only [List.length_append, length_delimit]
    omega
  have hmin := min_le_right B s.length
  have hlen := length_le_total hh (Dp ++ Cp)
  rw [total_append, List.length_append] at hlen
  have hinfC : ∀ w ∈ Cp, w <:+: s := fun w hw => hc ▸ List.infix_of_mem_flatten hw
  have hE : 2 * (bitEncode s).length + 1 ≤ 6 * n + 1 := by omega
  have hD : (bitEncode Dp).length ≤ n * (6 * n + 1) :=
    (enc_words_le fun w hw => enc_infix (hinf w hw)).trans (Nat.mul_le_mul (by omega) hE)
  have hC : (bitEncode Cp).length ≤ n * (6 * n + 1) :=
    (enc_words_le fun w hw => enc_infix (hinfC w hw)).trans (Nat.mul_le_mul (by omega) hE)
  have hR : (bitEncode R).length ≤ n * (8 * (n * (6 * n + 1)) + 11) :=
    hRenc.trans (Nat.mul_le_mul (by rw [total_append]; omega) (by omega))
  rw [enc_pair, enc_pair]
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-! ### Decoding raw bits -/

private theorem decode_list_cases {α : Type} [BitstringEncoding α] {x : Bits} {u : List α}
    (h : bitDecode x = some u) : (x = [] ∧ u = []) ∨
      ∃ p r a v, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some v ∧
        u = a :: v := by
  cases hu : undelimit x with
  | none =>
    rcases x with _ | ⟨b, x⟩
    · have h0 : bitDecode (α := List α) ([] : Bits) = some [] := rfl
      rw [h0] at h
      exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [decode_list_none_of_undelimit_none (List.cons_ne_nil b x) hu] at h
      cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    subst hx
    rw [decode_list_delimit] at h
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact Or.inr ⟨p, r, a, v, rfl, ha, hv, rfl⟩

private theorem decode_append {α : Type} [BitstringEncoding α] {a b : Bits} {u v : List α}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    bitDecode (a ++ b) = some (u ++ v) := by
  induction u generalizing a with
  | nil =>
    rcases decode_list_cases ha with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, -, h⟩
    · exact hb
    · cases h
  | cons y u ih =>
    rcases decode_list_cases ha with ⟨-, h⟩ | ⟨p, r, a', v', rfl, hp, hr, h⟩
    · cases h
    · simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.append_assoc, decode_list_delimit, hp, Option.bind_some, ih hr, Option.map_some,
        List.cons_append]

private theorem unframe_delimit (p r : Bits) :
    unframeBits (delimit p ++ r) = p ++ unframeBits r := by
  have hp : p.flatMap (fun b => [b]) = p := by induction p <;> simp_all
  unfold unframeBits
  rw [blocks_frame, hp]
  simp

private theorem decode_unframe {α : Type} [BitstringEncoding α] {x : Bits} {us : List (List α)}
    (hx : bitDecode x = some us) : bitDecode (unframeBits x) = some us.flatten := by
  induction us generalizing x with
  | nil =>
    rcases decode_list_cases hx with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, -, h⟩
    · rw [show unframeBits [] = [] from blocks_nil _ _ _]
      rfl
    · cases h
  | cons u us ih =>
    rcases decode_list_cases hx with ⟨-, h⟩ | ⟨p, r, a, v, rfl, hp, hr, h⟩
    · cases h
    · simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [unframe_delimit, List.flatten_cons]
      exact decode_append hp (ih hr)

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c a b : Bits} {u : List α} {v : List β}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) (Q : α → β → Prop)
    (hp : ∀ x y i j, bitDecode x = some i → bitDecode y = some j → (P c x y = true ↔ Q i j)) :
    all2 P c a b = true ↔ List.Forall₂ Q u v := by
  classical
  rw [all2_decode (Q := fun i j => decide (Q i j)) ha hb fun x y i j hx hy =>
    Bool.eq_iff_iff.mpr ((hp x y i j hx hy).trans decide_eq_true_iff.symm),
    List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  simp only [Prod.forall, decide_eq_true_iff]

/-! ### The verifier on raw bits -/

private def ltK (k a : Bits) : Bool := decide (decodeNat a < decodeNat k)

private def eqWord (x y : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] x y

private def eqWords (x y : Bits) : Bool := all2 (fun _ => eqWord) [] x y

private def splitTest (ctx t : Bits) : Bool :=
  let m := firstFrame (afterFrame t)
  eqWords (firstFrame t ++ m ++ afterFrame (afterFrame t)) (firstFrame ctx) &&
    frameLt (bitEncode (1 : ℕ)) m && eqWord (unframeBits m) (afterFrame ctx)

private def rowTest (ctx a r : Bits) : Bool :=
  (frameCountEq (bitEncode (1 : ℕ)) a && frameCountEq (bitEncode (1 : ℕ)) r) ||
    (frameLt (bitEncode (1 : ℕ)) a && frameCountEq (firstFrame ctx) r &&
      anyF splitTest (delimit (afterFrame ctx) ++ a) r)

private def raw (x z : Bits) : Bool :=
  let kb := firstFrame x
  let sb := firstFrame (afterFrame x)
  let hb := firstFrame (afterFrame (afterFrame x))
  let bb := afterFrame (afterFrame (afterFrame x))
  let d := firstFrame z
  let c := firstFrame (afterFrame z)
  let r := afterFrame (afterFrame z)
  allF ltK kb sb && decide (0 < decodeNat hb) && decide (0 < decodeNat bb) &&
    allF ltK kb (unframeBits d) && eqWord (unframeBits c) sb && !frameLt bb (unframeBits r) &&
    all2 rowTest (delimit hb ++ d) (d ++ c) r

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ExternalMacroDataCompressionInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2

private theorem nat_roundtrip (n : ℕ) : decodeNat (bitEncode n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

private theorem eqWord_iff {x y : Bits} {a b : List ℕ} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : eqWord x y = true ↔ a = b := by
  unfold eqWord
  rw [all2_iff hx hy Eq fun _ _ _ _ ha hb => by
    simp only [Option.some.inj ha, Option.some.inj hb, decide_eq_true_iff],
    List.forall₂_eq_eq_eq]

private theorem eqWords_iff {x y : Bits} {a b : Words} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : eqWords x y = true ↔ a = b := by
  unfold eqWords
  rw [all2_iff (P := fun _ => eqWord) hx hy Eq fun _ _ _ _ ha hb => eqWord_iff ha hb,
    List.forall₂_eq_eq_eq]

private theorem splitTest_iff {d a t : Bits} {D : Words} {v : List ℕ} {T : Split}
    (hd : bitDecode d = some D) (ha : bitDecode a = some v) (ht : bitDecode t = some T) :
    splitTest (delimit d ++ a) t = true ↔ Splits D v T := by
  obtain ⟨l, m, u⟩ := T
  obtain ⟨hl, hmu⟩ := decode_pair_fields ht
  obtain ⟨hm, hu⟩ := decode_pair_fields hmu
  simp only [splitTest, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    eqWords_iff (decode_append (decode_append hl hm) hu) hd, frameLt_decode hm, nat_roundtrip,
    decide_eq_true_iff, eqWord_iff (decode_unframe hm) ha, Splits, and_assoc]

private theorem rowTest_iff {hb d a r : Bits} {D : Words} {v : List ℕ} {R : List Split}
    (hd : bitDecode d = some D) (ha : bitDecode a = some v) (hr : bitDecode r = some R) :
    rowTest (delimit hb ++ d) a r = true ↔ RowOk (decodeNat hb) D v R := by
  classical
  have ht (t : Bits) (T : Split) (he : bitDecode t = some T) :
      splitTest (delimit d ++ a) t = decide (Splits D v T) :=
    Bool.eq_iff_iff.mpr ((splitTest_iff hd ha he).trans decide_eq_true_iff.symm)
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ha,
    frameCountEq_decode hr, frameLt_decode ha, nat_roundtrip, anyF_decode hr ht, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_iff, List.any_eq_true, RowOk, and_assoc]

private theorem raw_iff {x z : Bits} {i : ExternalMacroDataCompressionInstance} {Z : Cert}
    (hx : bitDecode x = some i) (hz : bitDecode z = some Z) : raw x z = true ↔ Accepts i Z := by
  obtain ⟨k, s, h, B⟩ := i
  obtain ⟨D, C, R⟩ := Z
  obtain ⟨hk, h1⟩ := decode_pair_fields hx
  obtain ⟨hs, h2⟩ := decode_pair_fields h1
  obtain ⟨hh, hB⟩ := decode_pair_fields h2
  obtain ⟨hd, h3⟩ := decode_pair_fields hz
  obtain ⟨hc, hr⟩ := decode_pair_fields h3
  have eh : decodeNat (firstFrame (afterFrame (afterFrame x))) = h := Option.some.inj hh
  have letters {y : Bits} {w : List ℕ} (hy : bitDecode y = some w) :
      allF ltK (firstFrame x) y = w.all fun a => decide (a < k) :=
    allF_decode hy fun _ _ ha => by
      simp only [ltK]
      rw [Option.some.inj ha, Option.some.inj hk]
  simp only [raw, letters hs, letters (decode_unframe hd), Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_iff, eqWord_iff (decode_unframe hc) hs, frameLt_decode (decode_unframe hr),
    eh, Option.some.inj hB, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    all2_iff (decode_append hd hc) hr (RowOk h D) fun _ _ _ _ ha ht => by
      rw [← eh]
      exact rowTest_iff hd ha ht,
    Accepts, and_assoc]

/-! ### Polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyUnframe : IsPolyTime unframeBits := polyBlocks _ _ _

private theorem polyWord {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun b => eqWord (x b) (y b) := by
  unfold eqWord
  apply polyAll2 _ (polyConst []) hx hy
  exact polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem polyWords {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun b => eqWords (x b) (y b) := by
  unfold eqWords
  apply polyAll2 _ (polyConst []) hx hy
  exact polyWord (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem polySplit : IsPolyTime fun b => splitTest (firstFrame b) (afterFrame b) := by
  have hl := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hm := ht.comp polyFirstFrame
  have hu := ht.comp polyAfterFrame
  have he := polyWords (polyAppend (polyAppend hl hm) hu) (polyFirstFrame.comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and he (polyFrameLt (polyConst (bitEncode (1 : ℕ))) hm))
    (polyWord (hm.comp polyUnframe) (polyFirstFrame.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun b => rowTest (firstFrame b)
    (firstFrame (afterFrame b)) (afterFrame (afterFrame b)) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have one := polyConst (bitEncode (1 : ℕ))
  exact combine Bool.or (combine Bool.and (polyFrameCountEq one ha) (polyFrameCountEq one hr))
    (combine Bool.and (combine Bool.and (polyFrameLt one ha)
      (polyFrameCountEq (polyFirstFrame.comp polyFirstFrame) hr))
      (polyAnyF polySplit (polyPack (polyFirstFrame.comp polyAfterFrame) ha) hr))

private theorem polyRaw {x z : Bits → Bits} (hx : IsPolyTime x) (hz : IsPolyTime z) :
    IsPolyTime fun b => raw (x b) (z b) := by
  have hk := hx.comp polyFirstFrame
  have hs := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hh := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hB := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hd := hz.comp polyFirstFrame
  have hc := (hz.comp polyAfterFrame).comp polyFirstFrame
  have hr := (hz.comp polyAfterFrame).comp polyAfterFrame
  have hlt : IsPolyTime fun b => ltK (firstFrame b) (afterFrame b) := by
    unfold ltK
    exact polyNatLt polyAfterFrame polyFirstFrame
  have l1 := polyAllF hlt hk hs
  have l2 := polyAllF hlt hk (hd.comp polyUnframe)
  have p1 : IsPolyTime fun b => decide (0 < decodeNat (firstFrame (afterFrame (afterFrame
      (x b))))) := polyNatLt (polyConst []) hh
  have p2 : IsPolyTime fun b => decide (0 < decodeNat (afterFrame (afterFrame (afterFrame
      (x b))))) := polyNatLt (polyConst []) hB
  have output := polyWord (hc.comp polyUnframe) hs
  have budget := polyNotB (polyFrameLt hB (hr.comp polyUnframe))
  have rows := polyAll2 polyRow (polyPack hh hd) (polyAppend hd hc) hr
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and l1 p1) p2) l2) output) budget) rows

private theorem polyVerify : IsPolyTime verify := by
  have nums := polyDecodable_list polyDecodable_nat
  have words := polyDecodable_list nums
  have split := polyDecodable_prod words (polyDecodable_prod words words)
  have hi : PolyDecodable ExternalMacroDataCompressionInstance := polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod nums (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have hc : PolyDecodable Cert := polyDecodable_prod words
    (polyDecodable_prod words (polyDecodable_list (polyDecodable_list split)))
  have hx := polyFirstFrame.comp polyUnframe
  have hz := polyAfterFrame.comp polyUnframe
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hz)) (polyRaw hx hz))
  rintro ⟨x, z⟩
  simp only [enc_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

end Helpers

/-- **EXTERNAL MACRO DATA COMPRESSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem externalMacroDataCompression_mem_NP :
    externalMacroDataCompressionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := ExternalMacroDataCompressionInstance)
    x with
  | none => simp [externalMacroDataCompressionDec, hx, verify]
  | some i =>
    simp only [externalMacroDataCompressionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, ha⟩ := complete hx hw hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode z, hz, ?_⟩
      have hr := (raw_iff hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode z)).mpr ha
      simp [verify, hx, hr]
    · rintro ⟨z, _, hz⟩
      cases hd : MetaMathlibExt.BitstringEncoding.bitDecode (α := Cert) z with
      | none => simp [verify, hd] at hz
      | some Z =>
        apply sound (z := Z)
        simp only [verify, Bool.and_eq_true] at hz
        exact (raw_iff hx hd).mp hz.2

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
