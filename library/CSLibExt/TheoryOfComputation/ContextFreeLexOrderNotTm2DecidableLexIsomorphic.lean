/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Encoded
public import CSLibExt.Computability.Languages.LexOrder
import CSLibExt.Computability.Decidability.PCPApplications
import CSLibExt.Computability.Decidability.PCPBinary
import CSLibExt.Computability.Languages.ContextFree.TerminalCoding

set_option autoImplicit false

/-!
# Equality of order types of context-free lexicographic orders is undecidable

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, and $<_\ell$
is their lexicographic order: $u <_\ell v$ if $u$ is a proper prefix of $v$, or $u = x0y$ and
$v = x1z$ for some words $x, y, z$. No multi-stack Turing machine decides whether the languages of
two encoded context-free grammars over $\{0,1\}$, ordered by $<_\ell$, are isomorphic.

The proof reduces from the undecidable question whether a context-free grammar over a finite
alphabet $T$ generates every word over $T$ (`Cslib.Decidability.exists_not_tm2Decidable_univ`).
Give each letter of $T$ a code $1^{n+1}0$, with different $n$ for different letters, and let $c(u)$
be the concatenation of the codes of the letters of $u$. A language $L$ over $T$ goes to the
language $K(L)$ of the binary words $c(u)\,0\,x\,1$ in which $u \in L$, or $x$ is empty, or $x = 1$.

* If $L$ contains every word, then $K(L)$ consists of all words $c(u)\,0\,x\,1$, and its
  lexicographic order is dense.
* If $u \notin L$, then $c(u)\,0\,1 <_\ell c(u)\,0\,1\,1$ are words of $K(L)$ with no word of $K(L)$
  between them, so its lexicographic order is not dense.

So $K(L)$ and $K(T^*)$ have isomorphic lexicographic orders exactly when $L = T^*$. A primitive
recursive map takes an encoded grammar for $L$ to an encoded grammar for $K(L)$.

## Main results

* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic`: it is undecidable whether the
  lexicographic orders of the languages of two context-free grammars have the same order type.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorems 3.3 and 3.4, Remark 2.1 and the definitions of Section 2, in the numbering of that
  version.
-/

public section

namespace Cslib.Decidability

open Cslib.Language

variable {T : Type*}

/-! ### The marked language and its lexicographic order -/

/-- **Marked language.** For a map $\varphi$ from letters to binary words and a language $L$, the
words $c(u)\,0\,x\,1$ in which $u \in L$, or $x$ is empty, or $x = 1$, where $c(u)$ is the
concatenation of the words $\varphi(a)$ over the letters $a$ of $u$. -/
private def markLang (φ : T → List Bool) (L : Language T) : Language Bool :=
  {w | ∃ u x, (u ∈ L ∨ x = [] ∨ x = [true]) ∧ w = u.flatMap φ ++ false :: (x ++ [true])}

/-- **Letter code.** For a numbering $e$ of the letters, the code of a letter $a$ is
$1^{e(a)+1}0$. -/
private def letterCode (e : T → ℕ) : T → List Bool := Post.unaryCode fun a ↦ e a + 1

private theorem lt_append_of_ne_nil (w : List Bool) {z : List Bool} (hz : z ≠ []) :
    w < w ++ z :=
  lex_lt_iff.mpr (Or.inl ⟨z, hz, rfl⟩)

/-- A word containing a `1` is larger than `0ⁿ1`, where `n` is its length. -/
private theorem replicate_false_append_lt {z : List Bool} (hz : true ∈ z) :
    List.replicate z.length false ++ [true] < z := by
  induction z with
  | nil => simp at hz
  | cons b z ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons_lt_cons_iff]
    cases b with
    | true => exact Or.inl (by decide)
    | false => exact Or.inr ⟨rfl, ih (by simpa using hz)⟩

/-- A word strictly between `w` and `w1` starts with `w0`. -/
private theorem eq_append_false_of_lt_of_lt {w m : List Bool} (h₁ : w < m) (h₂ : m < w ++ [true]) :
    ∃ s, m = w ++ false :: s := by
  induction w generalizing m with
  | nil =>
    cases m with
    | nil => simp at h₁
    | cons b s =>
      cases b with
      | false => exact ⟨s, rfl⟩
      | true => simp at h₂
  | cons a w ih =>
    cases m with
    | nil => simp at h₁
    | cons b m =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h₁ h₂
      rcases h₁ with h₁ | ⟨rfl, h₁⟩
      · rcases h₂ with h₂ | ⟨rfl, -⟩
        · exact absurd h₁ h₂.asymm
        · exact absurd h₁ (lt_irrefl _)
      · rcases h₂ with h₂ | ⟨-, h₂⟩
        · exact absurd h₂ (lt_irrefl _)
        · obtain ⟨s, rfl⟩ := ih h₁ h₂
          exact ⟨s, rfl⟩

/-- **The marked language of a universal language is dense.** Let $\varphi$ map letters to binary
words. If $L$ contains every word, then the lexicographic order of the marked language of $L$ under
$\varphi$ is dense. -/
private theorem denselyOrdered_markLang (φ : T → List Bool) {L : Language T} (hL : ∀ u, u ∈ L) :
    DenselyOrdered {w // w ∈ markLang φ L} := by
  have hmem (u : List T) (x : List Bool) :
      u.flatMap φ ++ false :: (x ++ [true]) ∈ markLang φ L := ⟨u, x, Or.inl (hL u), rfl⟩
  refine ⟨?_⟩
  rintro ⟨_, u, x, _, rfl⟩ ⟨w', u', x', _, hw'⟩ hlt
  rcases lex_lt_iff.mp (Subtype.coe_lt_coe.mpr hlt) with ⟨z, hz, h⟩ | ⟨p, y, y', a, b, hab, h, h'⟩
  · have htrue : true ∈ z := by
      have hlast : (u.flatMap φ ++ false :: (x ++ [true]) ++ z).getLast? = some true :=
        (congrArg List.getLast? (h.symm.trans hw')).trans (by
          rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat])
      rw [List.getLast?_append_of_ne_nil _ hz] at hlast
      exact List.mem_of_getLast? hlast
    refine ⟨⟨_, hmem u (x ++ [true] ++ List.replicate z.length false)⟩, ?_, ?_⟩
    · refine Subtype.coe_lt_coe.mp ?_
      simpa using lt_append_of_ne_nil (u.flatMap φ ++ false :: (x ++ [true]))
        (z := List.replicate z.length false ++ [true]) (by simp)
    · refine Subtype.coe_lt_coe.mp (lt_of_lt_of_eq ?_ h.symm)
      simpa using List.append_left_lt (l₁ := u.flatMap φ ++ false :: (x ++ [true]))
        (replicate_false_append_lt htrue)
  · refine ⟨⟨_, hmem u (x ++ [true])⟩, ?_, ?_⟩
    · refine Subtype.coe_lt_coe.mp ?_
      simp
    · refine Subtype.coe_lt_coe.mp
        (lex_lt_iff.mpr (Or.inr ⟨p, y ++ [true], y', a, b, hab, ?_, h'⟩))
      have := congrArg (· ++ [true]) h
      simpa using this

/-- **Unique decoding.** Let the numbering $e$ of the letters be injective, and let $c(u)$ be the
concatenation of the codes $1^{e(a)+1}0$ of the letters $a$ of $u$. If
$c(u)\,0\,x = c(v)\,0\,y$, then $u = v$ and $x = y$. -/
private theorem flatMap_letterCode_append_inj {e : T → ℕ} (he : Function.Injective e)
    {u v : List T} {x y : List Bool}
    (h : u.flatMap (letterCode e) ++ false :: x = v.flatMap (letterCode e) ++ false :: y) :
    u = v ∧ x = y := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simpa using h
    | cons b v => simp [letterCode, Post.unaryCode, List.replicate_succ] at h
  | cons a u ih =>
    cases v with
    | nil => simp [letterCode, Post.unaryCode, List.replicate_succ] at h
    | cons b v =>
      simp only [List.flatMap_cons, letterCode, Post.unaryCode, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨hab, h⟩ := Post.eq_of_replicate_true_append h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨by rw [he (Nat.succ_injective hab)], rfl⟩

/-- **A missing word makes the marked language non-dense.** Let the numbering $e$ of the letters be
injective, and use the letter codes $1^{e(a)+1}0$. If $u \notin L$, then $c(u)\,0\,1$ and
$c(u)\,0\,1\,1$ are neighbours in the marked language of $L$, so its lexicographic order is not
dense. -/
private theorem not_denselyOrdered_markLang {e : T → ℕ} (he : Function.Injective e)
    {L : Language T} {u : List T} (hu : u ∉ L) :
    ¬DenselyOrdered {w // w ∈ markLang (letterCode e) L} := by
  intro hd
  let w := u.flatMap (letterCode e) ++ false :: ([] ++ [true])
  have hw : w ∈ markLang (letterCode e) L := ⟨u, [], by simp, rfl⟩
  have hw' : w ++ [true] ∈ markLang (letterCode e) L := ⟨u, [true], by simp, by simp [w]⟩
  obtain ⟨⟨m, v, x, hvx, hm⟩, h₁, h₂⟩ := hd.dense ⟨w, hw⟩ ⟨w ++ [true], hw'⟩
    (lt_append_of_ne_nil w (by simp))
  obtain ⟨s, hs⟩ :=
    eq_append_false_of_lt_of_lt (Subtype.coe_lt_coe.mpr h₁) (Subtype.coe_lt_coe.mpr h₂)
  obtain ⟨rfl, hx⟩ := flatMap_letterCode_append_inj he (v := u) (y := true :: false :: s)
    (hm.symm.trans (hs.trans (by simp [w])))
  rcases hvx with hv | rfl | rfl
  · exact hu hv
  · simp at hx
  · simp at hx

/-- **Isomorphism of marked languages expresses universality.** Let the numbering $e$ of the
letters be injective, and use the letter codes $1^{e(a)+1}0$. If $M$ contains every word, then the
marked languages of $L$ and $M$ have isomorphic lexicographic orders exactly when $L$ contains every
word. -/
private theorem lexIsomorphic_markLang_iff {e : T → ℕ} (he : Function.Injective e)
    {L M : Language T} (hM : ∀ u, u ∈ M) :
    LexIsomorphic (markLang (letterCode e) L) (markLang (letterCode e) M) ↔ ∀ u, u ∈ L := by
  constructor
  · rintro ⟨f⟩ u
    by_contra hu
    exact not_denselyOrdered_markLang he hu
      ((denselyOrdered_iff_of_orderIsoClass f).mpr (denselyOrdered_markLang _ hM))
  · intro hL
    have hLM : L = M := Set.ext fun u ↦ ⟨fun _ ↦ hM u, fun _ ↦ hL u⟩
    exact hLM ▸ LexIsomorphic.refl _

/-! ### A grammar for the marked language -/

/-- **Shifted production.** An encoded production with every nonterminal `n` renamed `n + 3`. -/
private def shiftRule (r : ℕ × List (ℕ ⊕ Bool)) : ℕ × List (ℕ ⊕ Bool) :=
  (r.1 + 3, r.2.map (Sum.map (· + 3) id))

private theorem decodeRule_shiftRule (r : ℕ × List (ℕ ⊕ Bool)) :
    EncodedCFG.decodeRule (shiftRule r) = mapRule (· + 3) (EncodedCFG.decodeRule r) := by
  simp only [EncodedCFG.decodeRule, shiftRule, mapRule, List.map_map, ContextFreeRule.mk.injEq,
    true_and]
  refine List.map_congr_left fun x _ ↦ ?_
  cases x <;> rfl

private theorem decode_codeRule (φ : T → List Bool) (a : T) :
    (EncodedCFG.decodeRule (2, (φ a).map Sum.inr ++ [Sum.inl 2])).output =
      (φ a).map Symbol.terminal ++
        Symbol.nonterminal 2 :: ([] : List Bool).map Symbol.terminal := by
  simp [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol, Function.comp_def]

private theorem mem_language_mapTerminals_iff [DecidableEq T] {φ : T → List Bool}
    {g : EncodedCFG T} {w : List Bool} :
    w ∈ (EncodedCFG.mapTerminals φ g).language ↔ ∃ u ∈ g.language, w = u.flatMap φ := by
  simp only [EncodedCFG.mem_language_mapTerminals, _root_.Language.Hom.lift_eq_flatMap, eq_comm]

/-- **Intended languages of the nonterminals.** For a map $\varphi$ from letters to binary words
and an encoded grammar $g$: nonterminal $0$ gets the marked language of the language of $g$, $1$
gets all binary words, $2$ gets all concatenations $\varphi(a_1) \cdots \varphi(a_k)$ for letters
$a_1, \dots, a_k$ with $k \ge 0$, and $n + 3$ gets the words generated from nonterminal $n$ of the
grammar $g$ with each terminal $a$ replaced by $\varphi(a)$. -/
private def markVal [DecidableEq T] (φ : T → List Bool) (g : EncodedCFG T) : ℕ → Language Bool
  | 0 => markLang φ g.language
  | 1 => ⊤
  | 2 => {w | ∃ u : List T, w = u.flatMap φ}
  | n + 3 => languageFrom (EncodedCFG.mapTerminals φ g).toCFG n

section Grammar

variable [Fintype T]

/-- **Fixed productions of the marked grammar.** For a finite alphabet $T$, a map $\varphi$ from
$T$ to binary words and $s \in \mathbb{N}$, the productions $N_0 \to N_{s+3}\,0\,N_1\,1$,
$N_0 \to N_2\,0\,1$, $N_0 \to N_2\,0\,1\,1$, $N_1 \to \varepsilon$, $N_1 \to 0\,N_1$,
$N_1 \to 1\,N_1$, $N_2 \to \varepsilon$ and $N_2 \to \varphi(a)\,N_2$ for each $a \in T$. -/
private noncomputable def markRules (φ : T → List Bool) (s : ℕ) : List (ℕ × List (ℕ ⊕ Bool)) :=
  [(0, [Sum.inl (s + 3), Sum.inr false, Sum.inl 1, Sum.inr true]),
    (0, [Sum.inl 2, Sum.inr false, Sum.inr true]),
    (0, [Sum.inl 2, Sum.inr false, Sum.inr true, Sum.inr true]),
    (1, []), (1, [Sum.inr false, Sum.inl 1]), (1, [Sum.inr true, Sum.inl 1]), (2, [])] ++
  (Finset.univ : Finset T).toList.map fun a ↦ (2, (φ a).map Sum.inr ++ [Sum.inl 2])

/-- **Marked grammar.** For a map $\varphi$ from a finite alphabet to binary words and an encoded
grammar $g$ with start nonterminal $s$, the encoded grammar with start nonterminal $0$, the fixed
productions for $\varphi$ and $s$, and the productions of $g$ with each terminal $a$ replaced by
$\varphi(a)$ and each nonterminal $n$ renamed $n + 3$. -/
private noncomputable def markGrammar (φ : T → List Bool) (g : EncodedCFG T) : EncodedCFG Bool :=
  ⟨0, markRules φ g.start ++ (EncodedCFG.mapTerminals φ g).rules.map shiftRule⟩

private theorem isValuation_markVal [DecidableEq T] (φ : T → List Bool) (g : EncodedCFG T) :
    IsValuation (markGrammar φ g).toCFG (markVal φ g) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
  simp only [markGrammar, markRules, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a, -, rfl⟩) | ⟨r, hr₀, rfl⟩ <;>
    intro w hw
  · obtain ⟨z, hz, x, -, rfl⟩ :=
      (Grammar.mem_evalForm_two (u := []) (v := [false]) (x := [true])).mp hw
    obtain ⟨u, hu, rfl⟩ := mem_language_mapTerminals_iff.mp hz
    exact ⟨u, x, Or.inl hu, by simp⟩
  · obtain ⟨z, ⟨u, rfl⟩, rfl⟩ := (Grammar.mem_evalForm_one (u := []) (v := [false, true])).mp hw
    exact ⟨u, [], by simp, by simp⟩
  · obtain ⟨z, ⟨u, rfl⟩, rfl⟩ :=
      (Grammar.mem_evalForm_one (u := []) (v := [false, true, true])).mp hw
    exact ⟨u, [true], by simp, by simp⟩
  · trivial
  · trivial
  · trivial
  · exact ⟨[], (Language.mem_one w).mp hw⟩
  · rw [decode_codeRule] at hw
    obtain ⟨z, ⟨u, rfl⟩, rfl⟩ := Grammar.mem_evalForm_one.mp hw
    exact ⟨a :: u, by simp⟩
  · rw [decodeRule_shiftRule, mapRule_output, evalForm_map] at hw
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.mpr ⟨r, hr₀, rfl⟩) hw

private theorem mem_languageFrom_markGrammar {φ : T → List Bool} {g : EncodedCFG T}
    {r : ℕ × List (ℕ ⊕ Bool)} (hr : r ∈ (markGrammar φ g).rules) {w : List Bool}
    (hw : w ∈ evalForm (languageFrom (markGrammar φ g).toCFG) (EncodedCFG.decodeRule r).output) :
    w ∈ languageFrom (markGrammar φ g).toCFG r.1 :=
  isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.mpr ⟨r, hr, rfl⟩) hw

private theorem bits_mem (φ : T → List Bool) (g : EncodedCFG T) (x : List Bool) :
    x ∈ languageFrom (markGrammar φ g).toCFG (1 : ℕ) := by
  induction x with
  | nil =>
    exact mem_languageFrom_markGrammar (r := (1, [])) (by simp [markGrammar, markRules])
      Language.nil_mem_one
  | cons b x ih =>
    exact mem_languageFrom_markGrammar (r := (1, [Sum.inr b, Sum.inl 1]))
      (by cases b <;> simp [markGrammar, markRules])
      ((Grammar.mem_evalForm_one (u := [b]) (v := [])).mpr ⟨x, ih, by simp⟩)

private theorem codes_mem (φ : T → List Bool) (g : EncodedCFG T) (u : List T) :
    u.flatMap φ ∈ languageFrom (markGrammar φ g).toCFG (2 : ℕ) := by
  induction u with
  | nil =>
    exact mem_languageFrom_markGrammar (r := (2, [])) (by simp [markGrammar, markRules])
      Language.nil_mem_one
  | cons a u ih =>
    refine mem_languageFrom_markGrammar (r := (2, (φ a).map Sum.inr ++ [Sum.inl 2]))
      (by simp [markGrammar, markRules]) ?_
    rw [decode_codeRule]
    exact Grammar.mem_evalForm_one.mpr ⟨_, ih, by simp⟩

private theorem shift_mem {φ : T → List Bool} {g : EncodedCFG T} {w : List Bool}
    (hw : w ∈ (EncodedCFG.mapTerminals φ g).language) :
    w ∈ languageFrom (markGrammar φ g).toCFG (g.start + 3 : ℕ) := by
  have h := derives_map_of_forall_mem (G := (markGrammar φ g).toCFG) (f := (· + 3)) (fun r hr ↦ by
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
    exact EncodedCFG.mem_toCFG_rules.mpr ⟨shiftRule e,
      List.mem_append_right _ (List.mem_map_of_mem he), decodeRule_shiftRule e⟩)
    (EncodedCFG.mem_language_iff.mp hw)
  simpa [List.map_map, map_mapSymbol_terminal] using h

/-- **Language of the marked grammar.** For a map $\varphi$ from a finite alphabet to binary words,
the marked grammar of an encoded grammar $g$ generates the marked language of the language of
$g$. -/
private theorem language_markGrammar [DecidableEq T] (φ : T → List Bool) (g : EncodedCFG T) :
    (markGrammar φ g).language = markLang φ g.language := by
  refine le_antisymm (language_le_of_valuation (isValuation_markVal φ g)) ?_
  rintro _ ⟨u, x, hu | rfl | rfl, rfl⟩
  · exact mem_languageFrom_markGrammar
      (r := (0, [Sum.inl (g.start + 3), Sum.inr false, Sum.inl 1, Sum.inr true]))
      (by simp [markGrammar, markRules])
      ((Grammar.mem_evalForm_two (u := []) (v := [false]) (x := [true])).mpr
        ⟨_, shift_mem (mem_language_mapTerminals_iff.mpr ⟨u, hu, rfl⟩), x, bits_mem φ g x,
          by simp⟩)
  · exact mem_languageFrom_markGrammar (r := (0, [Sum.inl 2, Sum.inr false, Sum.inr true]))
      (by simp [markGrammar, markRules])
      ((Grammar.mem_evalForm_one (u := []) (v := [false, true])).mpr
        ⟨_, codes_mem φ g u, by simp⟩)
  · exact mem_languageFrom_markGrammar
      (r := (0, [Sum.inl 2, Sum.inr false, Sum.inr true, Sum.inr true]))
      (by simp [markGrammar, markRules])
      ((Grammar.mem_evalForm_one (u := []) (v := [false, true, true])).mpr
        ⟨_, codes_mem φ g u, by simp⟩)

end Grammar

/-! ### The reduction is computable -/

private theorem primrec_shiftRule : Primrec shiftRule := by
  have hs : Primrec (Sum.map (· + 3) id : ℕ ⊕ Bool → ℕ ⊕ Bool) :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.sumInl.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 3))).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun x ↦ by cases x <;> rfl
  exact Primrec.pair (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
    (Primrec.list_map Primrec.snd (hs.comp Primrec.snd).to₂)

private theorem primrec_markGrammar [Fintype T] [Primcodable T] (φ : T → List Bool) :
    Primrec (markGrammar φ) := by
  have hrules : Primrec (markRules φ) :=
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.list_cons.comp
      (Primrec.sumInl.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3)))
      (Primrec.const _))) (Primrec.const _)).of_eq fun _ ↦ rfl
  exact (EncodedCFG.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp
    (hrules.comp EncodedCFG.primrec_start)
    (Primrec.list_map (EncodedCFG.primrec_rules.comp
      (EncodedCFG.primrec_mapTerminals (Primrec.dom_finite φ)))
      (primrec_shiftRule.comp Primrec.snd).to₂))).of_eq fun _ ↦ rfl

/-- **Equality of order types of context-free lexicographic orders is undecidable.** Let words over
$\{0,1\}$ be lists of booleans, $0$ being false and $1$ being true, ordered lexicographically
($<_\ell$, with $0 < 1$). No multi-stack Turing machine decides, for two context-free grammars $G$
and $G'$ over $\{0,1\}$ given as a pair of encoded grammars, with $L(G)$ and $L(G')$ the languages
that $G$ and $G'$ generate from their start nonterminals, whether $(L(G), <_\ell)$ and
$(L(G'), <_\ell)$ are isomorphic, that is, have the same order type.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: derived there from Theorem 3.4 (Section 3, opening
paragraph, p. 3, and Section 4, p. 5), in the numbering of that version. -/
public theorem not_tm2Decidable_lexIsomorphic :
    ¬TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦
      LexIsomorphic p.1.language p.2.language := by
  obtain ⟨T, _, _, _, h⟩ := exists_not_tm2Decidable_univ
  intro hd
  have he : Function.Injective (Encodable.encode : T → ℕ) := Encodable.encode_injective
  let φ : T → List Bool := letterCode Encodable.encode
  refine h (tm2Decidable_of_manyOneReducible ⟨fun g : EncodedCFG T ↦
    (markGrammar φ g, markGrammar φ allWordsCFG),
    (Primrec.pair (primrec_markGrammar φ) (Primrec.const _)).to_comp, fun g ↦ ?_⟩ hd)
  simp only [language_markGrammar]
  exact (lexIsomorphic_markLang_iff he mem_language_allWordsCFG).symm

end Cslib.Decidability
