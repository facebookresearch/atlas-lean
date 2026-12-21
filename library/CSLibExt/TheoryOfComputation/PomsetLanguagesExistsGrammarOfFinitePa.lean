/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Automaton
public import CSLibExt.Computability.Automata.Pomset.Grammar

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Defs

/-!
# Grammars for the languages of finite pomset automata

For each state of an unrestricted pomset automaton with finitely many states over a
finite alphabet there is a context-free pomset grammar with finitely many nonterminals
and rules for the same language. The grammar has one nonterminal per pair of states,
tracking the
traces between them, plus a start symbol reaching the pairs from `q₀` to an accepting
state. Soundness says derivations satisfy the trace invariant; completeness says every
trace derives from its pair nonterminal.

## Main results

- `Cslib.Pomset.exists_grammar_of_finite_pa`: for each state of an unrestricted pomset
  automaton with finitely many states over a finite alphabet there is a context-free
  pomset grammar with finitely many nonterminals and rules for the same language.

Source: Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages:
rationality, context-freeness and automata*, J. Log. Algebr. Methods Program. 103 (2019),
130–153, Theorem 6.1, <https://arxiv.org/abs/1812.03058v2>.
-/

@[expose] public section

namespace Cslib.Pomset

open scoped Classical in
/-- `Cslib.Pomset.paCard Q` is the number of nonterminals of the grammar built from an
automaton with states `Q`: one per pair of states plus one start symbol. -/
private noncomputable def paCard (Q : Type*) [Fintype Q] : ℕ :=
  Fintype.card (Q × Q ⊕ Unit)

open scoped Classical in
/-- `Cslib.Pomset.paEquiv Q` indexes those nonterminals by `Fin (Cslib.Pomset.paCard Q)`. -/
private noncomputable def paEquiv (Q : Type*) [Fintype Q] :
    (Q × Q ⊕ Unit) ≃ Fin (paCard Q) :=
  Fintype.equivFin _

open scoped Classical in
/-- `Cslib.Pomset.paState p q` is the nonterminal tracking traces from `p` to `q`. -/
private noncomputable def paState {Q : Type*} [Fintype Q] (p q : Q) :
    Fin (paCard Q) :=
  paEquiv Q (Sum.inl (p, q))

open scoped Classical in
/-- `Cslib.Pomset.paStart` is the start nonterminal of the grammar. -/
private noncomputable def paStart {Q : Type*} [Fintype Q] : Fin (paCard Q) :=
  paEquiv Q (Sum.inr ())

open scoped Classical in
/-- `Cslib.Pomset.paRules A q₀` collects the productions of the grammar for the language
of `A` at `q₀`: the start symbol reaches every pair from `q₀` to an accepting state, each
diagonal pair derives the empty pomset, each letter step derives its letter, each pair
splits sequentially over every intermediate state, and each fork target derives the
parallel product of branch pairs ending in accepting states. -/
private noncomputable def paRules {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) : Finset (Fin (paCard Q) × Term (Fin (paCard Q)) α) :=
  Finset.univ.image (fun f : { f : Q // f ∈ A.final } =>
    (paStart, Term.var (paState q₀ f.val))) ∪
    (Finset.univ.image (fun p : Q => (paState p p, Term.empty)) ∪
    (Finset.univ.image (fun pa : Q × α =>
      (paState pa.1 (A.delta pa.1 pa.2), Term.letter pa.2)) ∪
    (Finset.univ.image (fun pqr : Q × Q × Q =>
      let (p, q, r) := pqr
      (paState p r, Term.seq (Term.var (paState p q)) (Term.var (paState q r)))) ∪
    Finset.univ.image
      (fun qrs : Q × Q × Q × { f : Q // f ∈ A.final } × { f : Q // f ∈ A.final } =>
        let (q, r, s, r', s') := qrs
        (paState q (A.gamma q r s),
          Term.par (Term.var (paState r r'.val)) (Term.var (paState s s'.val)))))))

open scoped Classical in
/-- `Cslib.Pomset.paGrammar A q₀` is the finite context-free pomset grammar for the
language of `A` at `q₀`. -/
private noncomputable def paGrammar {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) : Grammar (Fin (paCard Q)) α :=
  { start := paStart, rules := paRules A q₀ }

open scoped Classical in
/-- The start symbol of `Cslib.Pomset.paGrammar A q₀` is `Cslib.Pomset.paStart`. -/
private theorem paGrammar_start {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) : (paGrammar A q₀).start = paStart :=
  rfl

open scoped Classical in
/-- The rules of `Cslib.Pomset.paGrammar A q₀` are `Cslib.Pomset.paRules A q₀`. -/
private theorem paGrammar_rules {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) : (paGrammar A q₀).rules = paRules A q₀ :=
  rfl

open scoped Classical in
/-- `Cslib.Pomset.paPred A q₀ i u` interprets nonterminal `i` of
`Cslib.Pomset.paGrammar A q₀`: a pair nonterminal holds the traces it tracks, and the
start symbol holds the language of `A` at `q₀`. -/
private noncomputable def paPred {α Q : Type*} [Fintype Q]
    (A : PA Q α) (q₀ : Q) : Fin (paCard Q) → Pom α → Prop :=
  fun i u =>
    match (paEquiv Q).symm i with
    | Sum.inl (p, q) => A.Trace p u q
    | Sum.inr () => u ∈ A.language q₀

open scoped Classical in
/-- The invariant `Cslib.Pomset.paPred` at a pair nonterminal is the tracked trace. -/
private theorem paPred_state {α Q : Type*} [Fintype Q]
    (A : PA Q α) (q₀ p q : Q) (u : Pom α) :
    paPred A q₀ (paState p q) u = A.Trace p u q := by
  simp [paPred, paState]

open scoped Classical in
/-- The invariant `Cslib.Pomset.paPred` at the start symbol is language membership. -/
private theorem paPred_start {α Q : Type*} [Fintype Q]
    (A : PA Q α) (q₀ : Q) (u : Pom α) :
    paPred A q₀ paStart u = (u ∈ A.language q₀) := by
  simp [paPred, paStart]

open scoped Classical in
/-- `Cslib.Pomset.paTermPred A q₀ t u` is the soundness invariant for terms: the empty
term holds the empty pomset, a letter term its atom, a variable its
`Cslib.Pomset.paPred` interpretation, and each product the corresponding product of the
interpretations of its factors. -/
private inductive paTermPred {α Q : Type*} [Fintype Q]
    (A : PA Q α) (q₀ : Q) : Term (Fin (paCard Q)) α → Pom α → Prop where
  | empty : paTermPred A q₀ Term.empty empty
  | letter (a : α) : paTermPred A q₀ (Term.letter a) (atom a)
  | var {i : Fin (paCard Q)} {u : Pom α} :
      paPred A q₀ i u → paTermPred A q₀ (Term.var i) u
  | seq {t v : Term (Fin (paCard Q)) α} {x y : Pom α} :
      paTermPred A q₀ t x → paTermPred A q₀ v y →
      paTermPred A q₀ (Term.seq t v) (seq x y)
  | par {t v : Term (Fin (paCard Q)) α} {x y : Pom α} :
      paTermPred A q₀ t x → paTermPred A q₀ v y →
      paTermPred A q₀ (Term.par t v) (par x y)

open scoped Classical in
/-- The start productions of `Cslib.Pomset.paGrammar A q₀` reach every pair from `q₀` to an
accepting state. -/
private theorem paRules_start {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) (f : { f : Q // f ∈ A.final }) :
    (paStart, Term.var (paState q₀ f.val)) ∈ (paGrammar A q₀).rules := by
  rw [paGrammar_rules]
  simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨f, rfl⟩

open scoped Classical in
/-- Each diagonal pair of `Cslib.Pomset.paGrammar A q₀` derives the empty pomset. -/
private theorem paRules_refl {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) (p : Q) :
    (paState p p, Term.empty) ∈ (paGrammar A q₀).rules := by
  rw [paGrammar_rules]
  simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl ⟨p, rfl⟩)

open scoped Classical in
/-- Each letter step of `A` gives a letter production of `Cslib.Pomset.paGrammar A q₀`. -/
private theorem paRules_letter {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) (p : Q) (a : α) :
    (paState p (A.delta p a), Term.letter a) ∈ (paGrammar A q₀).rules := by
  rw [paGrammar_rules]
  simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inl ⟨(p, a), rfl⟩))

open scoped Classical in
/-- Each pair of `Cslib.Pomset.paGrammar A q₀` splits sequentially over every
intermediate state. -/
private theorem paRules_seq {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) (p q r : Q) :
    (paState p r, Term.seq (Term.var (paState p q)) (Term.var (paState q r))) ∈
      (paGrammar A q₀).rules := by
  rw [paGrammar_rules]
  simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(p, q, r), rfl⟩)))

open scoped Classical in
/-- Each fork target of `Cslib.Pomset.paGrammar A q₀` derives the parallel product of
branch pairs ending in accepting states. -/
private theorem paRules_fork {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) (q r s : Q) (r' s' : { f : Q // f ∈ A.final }) :
    (paState q (A.gamma q r s),
      Term.par (Term.var (paState r r'.val)) (Term.var (paState s s'.val))) ∈
      (paGrammar A q₀).rules := by
  rw [paGrammar_rules]
  simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(q, r, s, r', s'), rfl⟩)))

open scoped Classical in
/-- Derivations of `Cslib.Pomset.paGrammar A q₀` satisfy the soundness invariant
`Cslib.Pomset.paTermPred A q₀`: by induction on derivations, using the production each
variable step chooses. -/
private theorem paDerives_sound {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) {t : Term (Fin (paCard Q)) α} {u : Pom α}
    (h : (paGrammar A q₀).Derives t u) : paTermPred A q₀ t u := by
  induction h with
  | empty => exact .empty
  | letter a => exact .letter a
  | rule hmem _ ih =>
    rw [paGrammar_rules] at hmem
    simp only [paRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨f, h⟩ | ⟨p, h⟩ | ⟨pa, h⟩ | ⟨pqr, h⟩ | ⟨qrs, h⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ih with
      | var h =>
        rw [paPred_state] at h
        refine .var ?_
        rw [paPred_start]
        exact ⟨f.val, f.property, h⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ih
      refine .var ?_
      rw [paPred_state]
      exact PA.Trace.empty p
    · obtain ⟨p, a⟩ := pa
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ih
      refine .var ?_
      rw [paPred_state]
      exact PA.Trace.letter p a
    · obtain ⟨p, q, r⟩ := pqr
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ih with
      | seq hx hy =>
        cases hx with
        | var hx =>
          cases hy with
          | var hy =>
            rw [paPred_state] at hx hy
            refine .var ?_
            rw [paPred_state]
            exact PA.Trace.seq hx hy
    · obtain ⟨q, r, s, r', s'⟩ := qrs
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ih with
      | par hx hy =>
        cases hx with
        | var hx =>
          cases hy with
          | var hy =>
            rw [paPred_state] at hx hy
            refine .var ?_
            rw [paPred_state]
            exact PA.Trace.fork q hx r'.property hy s'.property
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | par _ _ ih1 ih2 => exact .par ih1 ih2

open scoped Classical in
/-- Every trace of `A` derives in `Cslib.Pomset.paGrammar A q₀` from the nonterminal
tracking it: by induction on traces, using the production matching each trace rule. -/
private theorem paTrace_complete {α Q : Type*} [Fintype Q] [Fintype α]
    (A : PA Q α) (q₀ : Q) {p q : Q} {u : Pom α}
    (h : A.Trace p u q) : (paGrammar A q₀).Derives (Term.var (paState p q)) u := by
  induction h with
  | empty q =>
    exact Grammar.Derives.rule (paRules_refl A q₀ q) Grammar.Derives.empty
  | letter q a =>
    exact Grammar.Derives.rule (paRules_letter A q₀ q a) (Grammar.Derives.letter a)
  | @seq p q r _ _ _ _ ih1 ih2 =>
    exact Grammar.Derives.rule (paRules_seq A q₀ p q r)
      (Grammar.Derives.seq ih1 ih2)
  | @fork r s r' s' _ _ q _ hr _ hs ih1 ih2 =>
    exact Grammar.Derives.rule (paRules_fork A q₀ q r s ⟨r', hr⟩ ⟨s', hs⟩)
      (Grammar.Derives.par ih1 ih2)

/-- Theorem 6.1, automaton to grammar: for each state of an unrestricted finite PA there
is a finite context-free pomset grammar for the same language. -/
public theorem exists_grammar_of_finite_pa {α Q : Type*} [Finite α] [Finite Q]
    (A : PA Q α) (q : Q) : ∃ (n : ℕ) (G : Grammar (Fin n) α), G.language = A.language q := by
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype α := Fintype.ofFinite α
  refine ⟨paCard Q, paGrammar A q, ?_⟩
  apply Set.ext
  intro u
  constructor
  · intro h
    have hs : paTermPred A q (Term.var (paGrammar A q).start) u :=
      paDerives_sound A q h
    rw [paGrammar_start] at hs
    cases hs with
    | var h => simpa [paPred_start] using h
  · intro h
    obtain ⟨r, hr, htr⟩ := h
    have hc := paTrace_complete A q htr
    change (paGrammar A q).Derives (Term.var (paGrammar A q).start) u
    rw [paGrammar_start]
    exact Grammar.Derives.rule (paRules_start A q ⟨r, hr⟩) hc

end Cslib.Pomset
