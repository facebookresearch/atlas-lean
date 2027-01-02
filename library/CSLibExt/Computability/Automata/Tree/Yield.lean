/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import CSLibExt.Computability.Languages.ContextFree.Basic

import CSLibExt.Computability.Automata.Tree.Determinization
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Lattice

/-!
# Yields of recognizable tree languages and derivation trees of context-free grammars

The yield, or frontier word, of a ground term lists the letters at its leaves from left to right.
Each constant of the ranked alphabet carries one letter or the empty word, so that a leaf for a
production with empty right-hand side contributes nothing. The derivation trees of a context-free
word grammar are ground terms over a finite ranked alphabet. A node where a production is applied
carries a nonterminal together with the length of the right-hand side; it is a leaf if this length
is `0`. Every other node is a leaf that carries a terminal. Terminals of grammars are taken in
`Type`, like the function symbols of the ranked alphabets.

## Main definitions

* `treeYield`: the yield of a ground term.
* `BottomUpTreeAutomaton.yieldGrammar`: a context-free grammar for the yields of the ground terms
  accepted by a bottom-up finite tree automaton.
* `derivationAlphabet`, `IsDerivationTree`, `derivationTrees`: the derivation trees of a
  context-free grammar as ground terms over a finite ranked alphabet.

## Main results

* `BottomUpTreeAutomaton.isRecognizable_derivationTrees` and `treeYield_image_derivationTrees`:
  the derivation trees of a grammar form a recognizable tree language whose yields form the
  language of the grammar.
* `BottomUpTreeAutomaton.IsRecognizable.isContextFree_treeYield`: the yields of a recognizable
  tree language form a context-free language.
* `isContextFree_iff_exists_treeYield`: the context-free languages are exactly the sets of yields
  of recognizable tree languages.
* `exists_isRecognizable_forall_derivationTrees_ne`: some recognizable tree language is not the set
  of derivation trees of a context-free grammar, even after renaming the node labels.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008),
  Theorem 2.4.3 (derivation trees and yields of context-free word grammars),
  <https://inria.hal.science/hal-03367725> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)
open Cslib.Language (evalForm evalSymbol IsValuation languageFrom)

/-! ## Yields -/

section Yield

variable {L : FirstOrder.Language} {T : Type*}

/-- **Word of a node symbol.** For an assignment that gives each constant of a ranked alphabet a
letter or no letter, the word that a symbol contributes to a yield: the one-letter word of its
letter for a constant that has one, and the empty word for a constant without a letter and for
every symbol of positive arity. -/
def leafWord (letter : L.Functions 0 → Option T) : {n : ℕ} → L.Functions n → List T
  | 0, f => (letter f).toList
  | _ + 1, _ => []

/-- **Yield of a ground term.** For an assignment that gives each constant of a ranked alphabet a
letter or no letter, the word of the letters at the leaves of a ground term, read from left to
right; a leaf without a letter contributes the empty word. The yield of `f(t₁, …, tₙ)` with
`n ≥ 1` is the concatenation of the yields of `t₁, …, tₙ` in this order. With the assignment
`some`, this is the word of the constants at the leaves. -/
def treeYield (letter : L.Functions 0 → Option T) : L.Term Empty → List T
  | .var x => nomatch x
  | .func f ts => leafWord letter f ++ (List.ofFn fun i ↦ treeYield letter (ts i)).flatten

/-- **Interpretation of a listed sentential form.** Under an assignment of languages to
nonterminals, a word lies in the language that the sentential form `X₁ ⋯ Xₙ` denotes exactly when
it is a concatenation `w₁ ⋯ wₙ` with each `wᵢ` in the language that the symbol `Xᵢ` denotes. -/
theorem mem_evalForm_ofFn {N : Type*} (V : N → _root_.Language T) {n : ℕ}
    (Xs : Fin n → _root_.Symbol T N) (w : List T) :
    w ∈ evalForm V (List.ofFn Xs) ↔
      ∃ ws : Fin n → List T, (∀ i, ws i ∈ evalSymbol V (Xs i)) ∧ (List.ofFn ws).flatten = w := by
  induction n generalizing w with
  | zero =>
    simp only [List.ofFn_zero, Language.evalForm_nil, Language.mem_one, List.flatten_nil]
    exact ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
  | succ n ih =>
    rw [List.ofFn_succ, Language.evalForm_cons, Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨ws, hws, rfl⟩ := (ih _ y).mp hy
      refine ⟨Fin.cons x ws, Fin.cases hx hws, ?_⟩
      simp [List.ofFn_succ]
    · rintro ⟨ws, hws, rfl⟩
      exact ⟨ws 0, hws 0, _, (ih _ _).mpr ⟨fun i ↦ ws i.succ, fun i ↦ hws i.succ, rfl⟩,
        by simp [List.ofFn_succ]⟩

end Yield

/-! ## Yields of a recognizable tree language -/

namespace BottomUpTreeAutomaton

variable {L : FirstOrder.Language} [Finite (Symbol L)] {T : Type*} {S : Type} [Finite S]

/-- The productions of the yield grammar of a bottom-up finite tree automaton, for an assignment
that gives each constant a letter or no letter: the initial nonterminal `none` rewrites to each
final state, and a state `q` rewrites to the word of `f` followed by `q₁ ⋯ qₙ` for each transition
on `f` from `q₁, …, qₙ` to `q`. -/
def yieldRules (A : BottomUpTreeAutomaton L S) (letter : L.Functions 0 → Option T) :
    Set (ContextFreeRule T (Option S)) :=
  {r | ∃ q ∈ A.final, r = ⟨none, [.nonterminal (some q)]⟩} ∪
    {r | ∃ (n : ℕ) (f : L.Functions n) (qs : Fin n → S) (q : S), A.step f qs q ∧
      r = ⟨some q, (leafWord letter f).map .terminal ++
        List.ofFn fun i ↦ .nonterminal (some (qs i))⟩}

/-- **Finitely many productions.** A bottom-up finite tree automaton over a finite ranked alphabet
has finitely many yield productions, for every assignment that gives each constant a letter or no
letter. -/
theorem finite_yieldRules (A : BottomUpTreeAutomaton L S) (letter : L.Functions 0 → Option T) :
    (A.yieldRules letter).Finite := by
  apply Set.Finite.union
  · refine (Set.finite_range fun q : S ↦
      (⟨none, [.nonterminal (some q)]⟩ : ContextFreeRule T (Option S))).subset ?_
    rintro _ ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  · refine (Set.finite_range fun p : Σ f : Symbol L, (Fin f.1 → S) × S ↦
      (⟨some p.2.2, (leafWord letter p.1.2).map _root_.Symbol.terminal ++
        List.ofFn fun i ↦ _root_.Symbol.nonterminal (some (p.2.1 i))⟩ :
          ContextFreeRule T (Option S))).subset ?_
    rintro _ ⟨n, f, qs, q, _, rfl⟩
    exact ⟨⟨⟨n, f⟩, qs, q⟩, rfl⟩

/-- **Yield grammar of a tree automaton.** For a bottom-up finite tree automaton over a finite
ranked alphabet and an assignment that gives each constant a letter or no letter, the context-free
grammar whose nonterminals are the states and one further initial nonterminal. The initial
nonterminal rewrites to each final state; a state `q` rewrites, for each transition on a symbol
`f` from `q₁, …, qₙ` to `q`, to `q₁ ⋯ qₙ` if `n ≥ 1`, and to the letter of `f` or the empty word
if `n = 0`. -/
noncomputable def yieldGrammar (A : BottomUpTreeAutomaton L S)
    (letter : L.Functions 0 → Option T) : ContextFreeGrammar T where
  NT := Option S
  initial := none
  rules := (A.finite_yieldRules letter).toFinset

/-- **Language of the yield grammar.** For a bottom-up finite tree automaton over a finite ranked
alphabet and an assignment that gives each constant a letter or no letter, the yield grammar
generates exactly the yields of the ground terms that the automaton accepts. -/
theorem language_yieldGrammar (A : BottomUpTreeAutomaton L S)
    (letter : L.Functions 0 → Option T) :
    (A.yieldGrammar letter).language = treeYield letter '' A.language := by
  apply Set.Subset.antisymm
  · let V : Option S → _root_.Language T := fun X ↦ X.elim
      (treeYield letter '' A.language) fun q ↦ treeYield letter '' {t | q ∈ A.rootStates t}
    have hV : ∀ r ∈ A.yieldRules letter, evalForm V r.output ≤ V r.input := by
      rintro _ (⟨q, hq, rfl⟩ | ⟨n, f, qs, q, hs, rfl⟩) w hw
      · dsimp only at hw
        rw [Language.evalForm_cons, Language.evalForm_nil, mul_one,
          Language.evalSymbol_nonterminal] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        exact ⟨t, (A.mem_language_iff_exists_mem_rootStates t).mpr ⟨q, hq, ht⟩, rfl⟩
      · dsimp only at hw
        rw [Language.evalForm_append, Language.evalForm_map_terminal] at hw
        obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
        obtain rfl : x = leafWord letter f := hx
        obtain ⟨ws, hws, rfl⟩ := (mem_evalForm_ofFn V _ y).mp hy
        choose ts hts hw using hws
        refine ⟨.func f ts, (A.mem_rootStates_func f ts q).mpr ⟨qs, hs, hts⟩, ?_⟩
        simp only [treeYield, hw]
    exact Language.language_le_of_valuation (g := A.yieldGrammar letter) (V := V)
      fun r hr ↦ hV r ((Set.Finite.mem_toFinset _).mp hr)
  · let W : Option S → _root_.Language T := languageFrom (A.yieldGrammar letter)
    have hW : ∀ r ∈ A.yieldRules letter, evalForm W r.output ≤ W r.input := fun r hr ↦
      Language.isValuation_languageFrom (g := A.yieldGrammar letter) r
        ((Set.Finite.mem_toFinset _).mpr hr)
    have hroot : ∀ (t : L.Term Empty) (q : S), q ∈ A.rootStates t →
        treeYield letter t ∈ W (some q) := by
      intro t
      induction t with
      | var x => exact x.elim
      | func f ts ih =>
        intro q hq
        obtain ⟨qs, hs, hc⟩ := (A.mem_rootStates_func f ts q).mp hq
        refine hW _ (Or.inr ⟨_, f, qs, q, hs, rfl⟩) ?_
        dsimp only
        rw [Language.evalForm_append, Language.evalForm_map_terminal]
        exact Language.mem_mul.mpr ⟨_, rfl, _,
          (mem_evalForm_ofFn _ _ _).mpr ⟨_, fun i ↦ ih i _ (hc i), rfl⟩, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hf, hq⟩ := (A.mem_language_iff_exists_mem_rootStates t).mp ht
    refine hW _ (Or.inl ⟨q, hf, rfl⟩) ?_
    dsimp only
    rw [Language.evalForm_cons, Language.evalForm_nil, mul_one, Language.evalSymbol_nonterminal]
    exact hroot t q hq

/-- **Yields of a recognizable tree language form a context-free language.** Let `K` be a
recognizable set of ground terms over a finite ranked alphabet, and give each constant of the
alphabet a letter or no letter. Then the set of the yields of the terms in `K` is a context-free
language.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 2.4.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). Constants without a letter are
the convention chosen here for the empty word. -/
theorem IsRecognizable.isContextFree_treeYield {K : Set (L.Term Empty)} (hK : IsRecognizable K)
    (letter : L.Functions 0 → Option T) :
    _root_.Language.IsContextFree (treeYield letter '' K : Set (List T)) := by
  obtain ⟨S, hS, A, rfl⟩ := hK
  exact ⟨A.yieldGrammar letter, A.language_yieldGrammar letter⟩

end BottomUpTreeAutomaton

/-! ## Derivation trees of a context-free grammar -/

section Derivation

variable {T : Type} (g : ContextFreeGrammar T)

/-- **Node labels of derivation trees.** For a context-free grammar, a label for nodes with `n`
children is one of the following: a terminal that occurs in some right-hand side of the grammar, if
`n` is `0`; or a nonterminal `A` together with `n`, for some production `A → X₁ ⋯ Xₙ` of the
grammar, where `n` may be `0`. The number is part of the label because a symbol of a ranked
alphabet has one arity. -/
inductive DerivationLabel : ℕ → Type where
  | terminal (a : T) (ha : ∃ r ∈ g.rules, .terminal a ∈ r.output) : DerivationLabel 0
  | nonterminal (A : g.NT) (n : ℕ)
      (h : ∃ Xs : Fin n → _root_.Symbol T g.NT, ⟨A, List.ofFn Xs⟩ ∈ g.rules) : DerivationLabel n

/-- **Ranked alphabet of derivation trees.** The function symbols of arity `n` are the node labels
of the derivation trees of a context-free grammar for nodes with `n` children, and there are no
relation symbols. -/
def derivationAlphabet : FirstOrder.Language.{0, 0} where
  Functions := DerivationLabel g
  Relations := fun _ ↦ Empty

/-- **The alphabet of derivation trees is finite.** A context-free grammar has finitely many
productions, so its derivation trees have finitely many node labels, whether or not the terminal
and nonterminal types are finite. -/
instance instFiniteSymbolDerivationAlphabet : Finite (Symbol (derivationAlphabet g)) := by
  let code : Symbol (derivationAlphabet g) → _root_.Symbol T g.NT × ℕ := fun f ↦
    match f with
    | ⟨_, .terminal a _⟩ => (.terminal a, 0)
    | ⟨_, .nonterminal A n _⟩ => (.nonterminal A, n)
  have hinj : Function.Injective code := by
    rintro ⟨_, f⟩ ⟨_, f'⟩ h
    cases f <;> cases f' <;> simp only [code, Prod.mk.injEq, Symbol.terminal.injEq,
      Symbol.nonterminal.injEq, reduceCtorEq, false_and] at h
    · obtain ⟨rfl, _⟩ := h
      rfl
    · obtain ⟨rfl, rfl⟩ := h
      rfl
  have hfin : (⋃ r ∈ g.rules, ((fun s ↦ (s, 0)) '' {s | s ∈ r.output}) ∪
      {(.nonterminal r.input, r.output.length)} : Set (_root_.Symbol T g.NT × ℕ)).Finite :=
    Set.Finite.biUnion g.rules.finite_toSet fun r _ ↦
      ((r.output.finite_toSet).image _).union (Set.finite_singleton _)
  refine Set.finite_univ_iff.mp (Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn)
  rintro _ ⟨⟨_, f⟩, _, rfl⟩
  cases f with
  | terminal a ha =>
    obtain ⟨r, hr, ha⟩ := ha
    exact Set.mem_biUnion hr (Or.inl ⟨_, ha, rfl⟩)
  | nonterminal A n h =>
    obtain ⟨Xs, hr⟩ := h
    exact Set.mem_biUnion hr (Or.inr (by simp [code]))

/-- **Derivation tree from a grammar symbol.** For a context-free grammar, the relation between a
grammar symbol and the ground terms that are its complete derivation trees. The only tree of a
terminal `a` that occurs in a right-hand side is the leaf labelled `a`; other terminals have no
tree. The trees of a nonterminal `A` are the ones whose root is
labelled `A` and whose children are, in order, trees of `X₁, …, Xₙ` for some production
`A → X₁ ⋯ Xₙ`; for a production with empty right-hand side the root is a leaf. -/
inductive IsDerivationTree : _root_.Symbol T g.NT → (derivationAlphabet g).Term Empty → Prop where
  | terminal (a : T) (ha : ∃ r ∈ g.rules, .terminal a ∈ r.output)
      (ts : Fin 0 → (derivationAlphabet g).Term Empty) :
      IsDerivationTree (.terminal a) (.func (DerivationLabel.terminal a ha) ts)
  | nonterminal {A : g.NT} {n : ℕ} (Xs : Fin n → _root_.Symbol T g.NT)
      (hr : ⟨A, List.ofFn Xs⟩ ∈ g.rules) (ts : Fin n → (derivationAlphabet g).Term Empty)
      (h : ∀ i, IsDerivationTree (Xs i) (ts i)) :
      IsDerivationTree (.nonterminal A) (.func (DerivationLabel.nonterminal A n ⟨Xs, hr⟩) ts)

/-- **Derivation trees of a context-free grammar.** The complete derivation trees of the initial
nonterminal of the grammar, as ground terms over the finite ranked alphabet of node labels. -/
def derivationTrees : Set ((derivationAlphabet g).Term Empty) :=
  {t | IsDerivationTree g (.nonterminal g.initial) t}

/-- **Letters of derivation-tree leaves.** The letter of a leaf labelled by a terminal is that
terminal. A leaf labelled by a nonterminal, where a production with empty right-hand side is
applied, has no letter. -/
def derivationLetter : (derivationAlphabet g).Functions 0 → Option T
  | .terminal a _ => some a
  | .nonterminal _ _ _ => none

variable {g}

/-- **Derivation trees with a nonterminal at the root.** For a context-free grammar, a ground term
whose root carries the nonterminal `A` and has `n` children is a derivation tree of a symbol `s`
exactly when `s` is `A` and the children are, in order, derivation trees of `X₁, …, Xₙ` for some
production `A → X₁ ⋯ Xₙ` of the grammar. -/
theorem isDerivationTree_nonterminal_iff {A : g.NT} {n : ℕ}
    (h : ∃ Xs : Fin n → _root_.Symbol T g.NT, ⟨A, List.ofFn Xs⟩ ∈ g.rules)
    (ts : Fin n → (derivationAlphabet g).Term Empty) (s : _root_.Symbol T g.NT) :
    IsDerivationTree g s (.func (DerivationLabel.nonterminal A n h) ts) ↔
      s = .nonterminal A ∧ ∃ Xs : Fin n → _root_.Symbol T g.NT,
        ⟨A, List.ofFn Xs⟩ ∈ g.rules ∧ ∀ i, IsDerivationTree g (Xs i) (ts i) := by
  constructor
  · intro ht
    cases ht with
    | nonterminal Xs hr _ hts => exact ⟨rfl, Xs, hr, hts⟩
  · rintro ⟨rfl, Xs, hr, hts⟩
    exact .nonterminal Xs hr ts hts

/-- **Derivation trees with a terminal at the root.** For a context-free grammar, the leaf
labelled by a terminal `a` is a derivation tree of a symbol `s` exactly when `s` is `a`. -/
theorem isDerivationTree_terminal_iff {a : T} (ha : ∃ r ∈ g.rules, .terminal a ∈ r.output)
    (ts : Fin 0 → (derivationAlphabet g).Term Empty) (s : _root_.Symbol T g.NT) :
    IsDerivationTree g s (.func (DerivationLabel.terminal a ha) ts) ↔ s = .terminal a := by
  constructor
  · intro ht
    cases ht
    rfl
  · rintro rfl
    exact .terminal a ha ts

/-- **Yields of the derivation trees from a nonterminal.** For a context-free grammar and one of
its nonterminals `A`, the yields of the derivation trees of `A` are exactly the words that the
grammar generates from `A`. -/
theorem treeYield_image_isDerivationTree (A : g.NT) :
    treeYield (derivationLetter g) '' {t | IsDerivationTree g (.nonterminal A) t} =
      languageFrom g A := by
  have hword : ∀ {n : ℕ} (A : g.NT)
      (h : ∃ Xs : Fin n → _root_.Symbol T g.NT, ⟨A, List.ofFn Xs⟩ ∈ g.rules),
      leafWord (L := derivationAlphabet g) (derivationLetter g)
        (DerivationLabel.nonterminal A n h) = [] := by
    intro n A h
    cases n <;> rfl
  apply Set.Subset.antisymm
  · have hsound : ∀ (s : _root_.Symbol T g.NT) (t : (derivationAlphabet g).Term Empty),
        IsDerivationTree g s t →
          treeYield (derivationLetter g) t ∈ evalSymbol (languageFrom g) s := by
      intro s t ht
      induction ht with
      | terminal a ha ts => exact List.append_nil [a]
      | nonterminal Xs hr ts _ ih =>
        refine Language.isValuation_languageFrom _ hr ((mem_evalForm_ofFn _ _ _).mpr
          ⟨_, ih, ?_⟩)
        simp only [treeYield, hword, List.nil_append]
    rintro _ ⟨t, ht, rfl⟩
    exact hsound _ t ht
  · let V : g.NT → _root_.Language T := fun A ↦
      treeYield (derivationLetter g) '' {t | IsDerivationTree g (.nonterminal A) t}
    have hV : IsValuation g V := by
      intro r hr w hw
      rw [← List.ofFn_get r.output] at hw
      obtain ⟨ws, hws, rfl⟩ := (mem_evalForm_ofFn V _ w).mp hw
      have hr' : ⟨r.input, List.ofFn r.output.get⟩ ∈ g.rules := by rwa [List.ofFn_get]
      have htree : ∀ i, ∃ t, IsDerivationTree g (r.output.get i) t ∧
          treeYield (derivationLetter g) t = ws i := by
        intro i
        have hi := hws i
        have hmem := List.get_mem r.output i
        generalize r.output.get i = s at hi hmem
        cases s with
        | terminal a =>
          exact ⟨_, .terminal a ⟨r, hr, hmem⟩ Fin.elim0, (List.append_nil [a]).trans hi.symm⟩
        | nonterminal B => exact hi
      choose ts hts hyield using htree
      refine ⟨_, .nonterminal _ hr' ts hts, ?_⟩
      simp only [treeYield, hword, List.nil_append, hyield]
    intro w hw
    have hle := Language.evalForm_le_of_derives hV hw
    rw [Language.evalForm_map_terminal] at hle
    have hmem := hle rfl
    rwa [Language.evalForm_cons, Language.evalForm_nil, mul_one,
      Language.evalSymbol_nonterminal] at hmem

/-- **Derivation trees yield the language of the grammar.** For a context-free grammar, the set of
the yields of its derivation trees is its language.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 2.4.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem treeYield_image_derivationTrees (g : ContextFreeGrammar T) :
    treeYield (derivationLetter g) '' derivationTrees g = g.language :=
  treeYield_image_isDerivationTree g.initial

/-- **Derivation trees form a recognizable tree language.** For a context-free grammar, the set of
its derivation trees is recognizable over the finite ranked alphabet of their node labels. The proof
uses an automaton whose states are the initial nonterminal and the symbols that occur in
productions.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 2.4.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem BottomUpTreeAutomaton.isRecognizable_derivationTrees (g : ContextFreeGrammar T) :
    IsRecognizable (derivationTrees g) := by
  let occ : Set (_root_.Symbol T g.NT) :=
    {.nonterminal g.initial} ∪ ⋃ r ∈ g.rules, {.nonterminal r.input} ∪ {s | s ∈ r.output}
  have hocc : occ.Finite := (Set.finite_singleton _).union <|
    Set.Finite.biUnion g.rules.finite_toSet fun r _ ↦
      (Set.finite_singleton _).union r.output.finite_toSet
  have : Finite occ := hocc
  let A : BottomUpTreeAutomaton (derivationAlphabet g) occ :=
    { final := {q | q.1 = .nonterminal g.initial}
      step := fun {n} f qs q ↦ match n, f, qs with
        | _, DerivationLabel.terminal a _, _ => q.1 = .terminal a
        | _, DerivationLabel.nonterminal B _ _, qs => q.1 = .nonterminal B ∧
            ⟨B, List.ofFn fun i ↦ (qs i).1⟩ ∈ g.rules }
  have hroot : ∀ (t : (derivationAlphabet g).Term Empty) (q : occ),
      q ∈ A.rootStates t ↔ IsDerivationTree g q.1 t := by
    intro t
    induction t with
    | var x => exact x.elim
    | func f ts ih =>
      intro q
      rw [mem_rootStates_func]
      cases f with
      | terminal a ha =>
        rw [isDerivationTree_terminal_iff]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h, fun i ↦ i.elim0⟩⟩
      | nonterminal B n h =>
        rw [isDerivationTree_nonterminal_iff]
        constructor
        · rintro ⟨qs, ⟨hq, hr⟩, hc⟩
          exact ⟨hq, _, hr, fun i ↦ (ih i _).mp (hc i)⟩
        · rintro ⟨hq, Xs, hr, hc⟩
          have hX : ∀ i, Xs i ∈ occ := fun i ↦
            Or.inr (Set.mem_biUnion hr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
          exact ⟨fun i ↦ ⟨Xs i, hX i⟩, ⟨hq, hr⟩, fun i ↦ (ih i _).mpr (hc i)⟩
  have hA : A.language = derivationTrees g := by
    ext t
    rw [mem_language_iff_exists_mem_rootStates]
    constructor
    · rintro ⟨q, hq, ht⟩
      have := (hroot t q).mp ht
      rwa [show q.1 = _ from hq] at this
    · intro ht
      exact ⟨⟨_, Or.inl rfl⟩, rfl, (hroot t _).mpr ht⟩
  exact hA ▸ A.isRecognizable_language_of_finite

/-- **Context-free languages are the yields of recognizable tree languages.** A word language is
context-free if and only if there are a finite ranked alphabet, an assignment that gives each of
its constants a letter or no letter, and a recognizable set of ground terms over it whose yields
are exactly the words of the language.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 2.4.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). Constants without a letter are
the convention chosen here for the empty word. -/
theorem isContextFree_iff_exists_treeYield (W : _root_.Language T) :
    W.IsContextFree ↔
      ∃ (L : FirstOrder.Language.{0, 0}) (_ : Finite (Symbol L))
        (letter : L.Functions 0 → Option T) (K : Set (L.Term Empty)),
        BottomUpTreeAutomaton.IsRecognizable K ∧ treeYield letter '' K = W := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨derivationAlphabet g, inferInstance, derivationLetter g, derivationTrees g,
      BottomUpTreeAutomaton.isRecognizable_derivationTrees g, treeYield_image_derivationTrees g⟩
  · rintro ⟨L, hL, letter, K, hK, rfl⟩
    exact hK.isContextFree_treeYield letter

/-- Symbols of a small ranked alphabet: a constant `a` and two unary symbols `f` and `g`. -/
private inductive UnarySymbol : ℕ → Type where
  | a : UnarySymbol 0
  | f : UnarySymbol 1
  | g : UnarySymbol 1

/-- The ranked alphabet with one constant `a` and two unary symbols `f` and `g`. -/
private def unaryAlphabet : FirstOrder.Language.{0, 0} where
  Functions := UnarySymbol
  Relations := fun _ ↦ Empty

/-- The alphabet of the symbols `a`, `f` and `g` is finite. -/
private theorem finite_unaryAlphabet : Finite (Symbol unaryAlphabet) := by
  let code : Symbol unaryAlphabet → Fin 3 := fun s ↦
    match s with
    | ⟨_, .a⟩ => 0
    | ⟨_, .f⟩ => 1
    | ⟨_, .g⟩ => 2
  apply Finite.of_injective code
  rintro ⟨_, x⟩ ⟨_, y⟩ h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- **A recognizable tree language that is no set of derivation trees.** There are a finite ranked
alphabet and a recognizable set `K` of ground terms over it such that `K` is not the set of the
derivation trees of any context-free grammar, whatever arity-preserving renaming of the node labels
into the alphabet is used to compare them; the renaming need not be injective. The proof takes
`K = {f(a), g(a)}`: every derivation tree whose root has one child has the initial nonterminal and
the number `1` as its root label, which cannot be renamed both `f` and `g`.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 2.4.3,
<https://inria.hal.science/hal-03367725> (not read; unverified). The comparison up to a renaming of
the labels and the set `K` are chosen here. -/
theorem exists_isRecognizable_forall_derivationTrees_ne :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : Finite (Symbol L)) (K : Set (L.Term Empty)),
      BottomUpTreeAutomaton.IsRecognizable K ∧
        ∀ (T : Type) (g : ContextFreeGrammar T) (φ : derivationAlphabet g →ᴸ L),
          φ.onTerm '' derivationTrees g ≠ K := by
  have := finite_unaryAlphabet
  let tree : unaryAlphabet.Functions 1 → unaryAlphabet.Term Empty := fun s ↦
    .func s fun _ ↦ .func UnarySymbol.a Fin.elim0
  refine ⟨unaryAlphabet, finite_unaryAlphabet, {tree UnarySymbol.f} ∪ {tree UnarySymbol.g},
    (BottomUpTreeAutomaton.isRecognizable_singleton _).union
      (BottomUpTreeAutomaton.isRecognizable_singleton _), ?_⟩
  intro T g φ himage
  have hroot : ∀ s : unaryAlphabet.Functions 1, tree s ∈ φ.onTerm '' derivationTrees g →
      ∃ h : ∃ Xs : Fin 1 → _root_.Symbol T g.NT, ⟨g.initial, List.ofFn Xs⟩ ∈ g.rules,
        φ.onFunction (DerivationLabel.nonterminal g.initial 1 h) = s := by
    rintro s ⟨t, ht, hφt⟩
    cases ht with
    | nonterminal Xs hr ts hts =>
      obtain ⟨rfl, hs, _⟩ := FirstOrder.Language.Term.func.inj hφt
      exact ⟨⟨Xs, hr⟩, eq_of_heq hs⟩
  obtain ⟨h, hf⟩ := hroot UnarySymbol.f (himage ▸ Or.inl rfl)
  obtain ⟨_, hg⟩ := hroot UnarySymbol.g (himage ▸ Or.inr rfl)
  cases hf.symm.trans hg

end Derivation

end Cslib.Automata
