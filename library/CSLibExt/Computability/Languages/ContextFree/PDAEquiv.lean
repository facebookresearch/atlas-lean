/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.PDA
public import Mathlib.Data.Finset.Prod

/-!
# From pushdown automata to context-free grammars

The classic triple construction: for a pushdown automaton `M` with finite
state and stack alphabets whose transitions consume letters from a finite
set `T₀`, the grammar with nonterminals `Option (σ × Γ × σ)` (where
`some (p, γ, q)` derives exactly the words that take `M` from state `p`
with stack `[γ]` to state `q` with empty stack) generates the language
accepted by `M`.

## Main results

* `Cslib.Language.pdaGrammar`: the triple grammar.
* `Cslib.Automata.PDA.pdaGrammar_language`: it generates `M.accepts`.
* `Cslib.Automata.PDA.isContextFree_accepts`: languages accepted by finite
  PDAs are context-free.
* `Cslib.Language.isContextFree_iff_exists_pda_accepts`: over a `Type`
  alphabet, the context-free languages are exactly the languages accepted
  by empty stack by finite pushdown automata.
-/

@[expose] public section

namespace Cslib.Language

open Automata

attribute [local instance] Classical.propDecidable

variable {T : Type*} {σ : Type} {Γ : Type} {M : PDA T σ Γ} {T₀ : Finset T}

/-- **Chain of triple nonterminals.** Write $(p, \gamma, q)$ for the nonterminal symbol given by
states $p, q$ and a stack symbol $\gamma$ (the nonterminals of the triple grammar are these
triples and one extra initial nonterminal). The chain form of a list $\gamma_1 \cdots \gamma_k$
of stack symbols along a nonempty list $s_0, s_1, \dots, s_m$ of states is the word
$(s_0, \gamma_1, s_1)(s_1, \gamma_2, s_2) \cdots (s_{j-1}, \gamma_j, s_j)$ with $j = \min(k, m)$:
consecutive states bracket each stack symbol. Along the empty list of states the chain form is
the empty word. In the intended use $m = k$, so every stack symbol is bracketed. -/
def chainForm : List Γ → List σ → List (Symbol T (Option (σ × Γ × σ)))
  | [], _ => []
  | _ :: _, [] => []
  | _ :: _, _ :: [] => []
  | γ :: γs, p :: q :: ss =>
    Symbol.nonterminal (some (p, γ, q)) :: chainForm γs (q :: ss)

theorem chainForm_nil (ss : List σ) :
    @chainForm T σ Γ [] ss = [] := rfl

theorem chainForm_cons_cons {γ : Γ} {γs : List Γ} {p q : σ} {ss : List σ} :
    @chainForm T σ Γ (γ :: γs) (p :: q :: ss) =
      Symbol.nonterminal (some (p, γ, q)) :: @chainForm T σ Γ γs (q :: ss) :=
  rfl

/-- **Chain forms consist of nonterminals.** For every list of stack symbols and every list of
states, every symbol of their chain form is a nonterminal. -/
theorem nonterminal_of_mem_chainForm {s : Symbol T (Option (σ × Γ × σ))}
    {γs : List Γ} {ss : List σ} (hs : s ∈ chainForm γs ss) :
    ∃ A, s = Symbol.nonterminal A := by
  fun_induction chainForm γs ss with
  | case4 γ γs p q ss ih => exact (List.mem_cons.mp hs).elim (⟨_, ·⟩) ih
  | _ => simp at hs

/-- Given an initial state `p` and one further state per symbol of `L₁ ++ L₂`, the chain
splits into chains for `L₁` and `L₂`, each with one further state per symbol. The second
chain starts at the last state of the first and ends at the original last state. -/
private theorem chainForm_append_split : ∀ (L₁ L₂ : List Γ) (p : σ) (ss : List σ),
    ss.length = (L₁ ++ L₂).length → ∃ ss₁ ss₂, ss₁.length = L₁.length ∧ ss₂.length = L₂.length ∧
      (p :: ss).getLast (List.cons_ne_nil _ _) =
        ((p :: ss₁).getLast (List.cons_ne_nil _ _) :: ss₂).getLast (List.cons_ne_nil _ _) ∧
      @chainForm T σ Γ (L₁ ++ L₂) (p :: ss) = @chainForm T σ Γ L₁ (p :: ss₁) ++
        @chainForm T σ Γ L₂ ((p :: ss₁).getLast (List.cons_ne_nil _ _) :: ss₂)
  | [], _, _, ss, h => ⟨[], ss, rfl, h, rfl, rfl⟩
  | _ :: _, _, _, [], h => by simp at h
  | _ :: L₁, L₂, _, q :: ss, h => by
    obtain ⟨ss₁, ss₂, h₁, h₂, hlast, hsplit⟩ :=
      chainForm_append_split L₁ L₂ q ss (by simpa using h)
    exact ⟨q :: ss₁, ss₂, by simp [h₁], h₂, hlast, congrArg (_ :: ·) hsplit⟩

variable [Fintype σ] [Fintype Γ]

/-- **Lists of states of a given length.** For a finite set $\sigma$ of states and a natural
number $n$, this is the finite set of all lists of length $n$ with entries in $\sigma$. It is
built recursively: for $n = 0$ it contains only the empty list, and for $n + 1$ it consists of
the lists obtained by putting a state $p \in \sigma$ in front of a list from the set for $n$. -/
noncomputable def stateLists : ℕ → Finset (List σ)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ stateLists n).image fun x => x.1 :: x.2

theorem mem_stateLists {n : ℕ} {ss : List σ} :
    ss ∈ stateLists n ↔ ss.length = n := by
  induction n generalizing ss with
  | zero => simp [stateLists]
  | succ n ih => cases ss <;> simp [stateLists, ih]

/-- **Terminal word of an optional input letter.** As a word of grammar symbols (terminals and
triple nonterminals), an input that is a letter $a$ contributes the one-symbol word consisting of
the terminal $a$, and the empty input $\varepsilon$ contributes the empty word. -/
def optTerms (opt : Option T) : List (Symbol T (Option (σ × Γ × σ))) :=
  opt.toList.map Symbol.terminal

/-- **Production of the triple grammar for a transition.** Let $p$ and $r$ be states, $\gamma$ a
stack symbol, $a$ an optional input letter, $\varepsilon_1 \cdots \varepsilon_k$ a list of stack
symbols and $s_1, \dots, s_m$ a list of states. Write $s_0 = r$ and let $q = s_m$ be the last
state of the list $s_0, s_1, \dots, s_m$ (so $q = r$ when $m = 0$). The production has
left-hand side the nonterminal $(p, \gamma, q)$, and its right-hand side is the letter $a$
(nothing if $a$ is absent) followed by the nonterminals $(s_{i-1}, \varepsilon_i, s_i)$ for
$i = 1, \dots, \min(k, m)$ in order.

It encodes a transition that in state $p$, reading $a$ (or no letter), pops $\gamma$, moves to
state $r$ and pushes $\varepsilon_1 \cdots \varepsilon_k$; the triple grammar uses it with
$m = k$. -/
def stepRule (p : σ) (γ : Γ) (opt : Option T) (r : σ) (εs : List Γ)
    (ss : List σ) : ContextFreeRule T (Option (σ × Γ × σ)) :=
  ⟨some (p, γ, (r :: ss).getLast (List.cons_ne_nil r ss)),
    optTerms opt ++ chainForm εs (r :: ss)⟩

omit [Fintype σ] [Fintype Γ] in
theorem stepRule_input {p : σ} {γ : Γ} {opt : Option T} {r : σ}
    {εs : List Γ} {ss : List σ} :
    (stepRule p γ opt r εs ss).input =
      some (p, γ, (r :: ss).getLast (List.cons_ne_nil r ss)) := rfl

omit [Fintype σ] [Fintype Γ] in
theorem stepRule_output {p : σ} {γ : Γ} {opt : Option T} {r : σ}
    {εs : List Γ} {ss : List σ} :
    (stepRule p γ opt r εs ss).output =
      optTerms opt ++ chainForm εs (r :: ss) := rfl

/-- **Triple grammar of a pushdown automaton.** Let $M$ be a pushdown automaton over the alphabet
$T$ with a finite set $\sigma$ of states, a finite stack alphabet $\Gamma$, start state $q_0$
and initial stack symbol $Z_0$, and let $T_0$ be a finite set of letters. The triple grammar of
$M$ and $T_0$ is the context-free grammar over $T$ whose nonterminals are an initial
nonterminal $S$ and the triples $(p, \gamma, q)$ with $p, q \in \sigma$ and $\gamma \in \Gamma$.
Its productions are the start productions $S \to (q_0, Z_0, q)$ for every state $q$, and the
transition productions: for every state $p$, stack symbol $\gamma$, input $a$ that is
$\varepsilon$ or a letter of $T_0$, transition of $M$ from $p$ on $a$ popping $\gamma$ that
moves to a state $r$ and pushes $\gamma_1 \cdots \gamma_k$, and all states $s_1, \dots, s_k$,
writing $s_0 = r$, the production
$$(p, \gamma, s_k) \to a\,(s_0, \gamma_1, s_1)(s_1, \gamma_2, s_2) \cdots (s_{k-1}, \gamma_k, s_k)$$
where $a$ is omitted when it is $\varepsilon$ (for $k = 0$ this is $(p, \gamma, r) \to a$).

The nonterminal $(p, \gamma, q)$ is meant to derive the words that take $M$ from state $p$ with
stack $\gamma$ to state $q$ with empty stack; transitions on letters outside $T_0$ are not
used. -/
noncomputable def pdaGrammar (M : PDA T σ Γ) (T₀ : Finset T) :
    ContextFreeGrammar T where
  NT := Option (σ × Γ × σ)
  initial := none
  rules :=
    (Finset.univ.image fun q =>
        (⟨none, [Symbol.nonterminal (some (M.start, M.startStack, q))]⟩ :
          ContextFreeRule T (Option (σ × Γ × σ)))) ∪
      (Finset.univ.biUnion fun p => Finset.univ.biUnion fun γ =>
        (insert none (T₀.image some)).biUnion fun opt =>
          (M.step p opt γ).biUnion fun y =>
            (stateLists y.2.length).image fun ss =>
              stepRule p γ opt y.1 y.2 ss)

theorem pdaGrammar_rules :
    (pdaGrammar M T₀).rules =
      (Finset.univ.image fun q =>
          (⟨none, [Symbol.nonterminal (some (M.start, M.startStack, q))]⟩ :
            ContextFreeRule T (Option (σ × Γ × σ)))) ∪
        (Finset.univ.biUnion fun p => Finset.univ.biUnion fun γ =>
          (insert none (T₀.image some)).biUnion fun opt =>
            (M.step p opt γ).biUnion fun y =>
              (stateLists y.2.length).image fun ss =>
                stepRule p γ opt y.1 y.2 ss) := rfl

/-- **Start productions of the triple grammar.** Let $M$ be a pushdown automaton with a finite
set of states, a finite stack alphabet, start state $q_0$ and initial stack symbol $Z_0$, and let
$T_0$ be a finite set of input letters. For every state $q$, the triple grammar of $M$ and $T_0$
contains the production $S \to (q_0, Z_0, q)$, where $S$ is its initial nonterminal. -/
theorem mem_rules_start {q : σ} :
    (⟨none, [Symbol.nonterminal (some (M.start, M.startStack, q))]⟩ :
        ContextFreeRule T (Option (σ × Γ × σ))) ∈
      (pdaGrammar M T₀).rules := by
  refine Finset.mem_union_left _ ?_
  exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩

/-- **Transition productions of the triple grammar.** Let $M$ be a pushdown automaton with a
finite set of states and a finite stack alphabet, and let $T_0$ be a finite set of input
letters. Let $a$ be either $\varepsilon$ or a letter in $T_0$, and suppose that $M$ has a
transition from state $p$ on $a$ popping the stack symbol $\gamma$ that moves to state $r$ and
pushes $\gamma_1 \cdots \gamma_k$. Then for all states $s_1, \dots, s_k$, writing $s_0 = r$,
the triple grammar of $M$ and $T_0$ contains the production
$$(p, \gamma, s_k) \to a\,(s_0, \gamma_1, s_1)(s_1, \gamma_2, s_2) \cdots (s_{k-1}, \gamma_k, s_k)$$
where $a$ is omitted when it is $\varepsilon$. -/
theorem mem_rules_step {p : σ} {γ : Γ} {opt : Option T} {r : σ}
    {εs : List Γ} {ss : List σ}
    (hopt : opt = none ∨ ∃ a ∈ T₀, opt = some a)
    (hstep : (r, εs) ∈ M.step p opt γ) (hss : ss.length = εs.length) :
    stepRule p γ opt r εs ss ∈ (pdaGrammar M T₀).rules := by
  have hopt' : opt ∈ insert none (T₀.image some) := by
    obtain rfl | ⟨a, ha, rfl⟩ := hopt <;> simp [*]
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_stateLists]
  exact ⟨p, γ, opt, hopt', (r, εs), hstep, ss, hss, rfl⟩

/-- **Productions of the triple grammar.** Let $M$ be a pushdown automaton with a finite set of
states, a finite stack alphabet, start state $q_0$ and initial stack symbol $Z_0$, and let $T_0$
be a finite set of input letters. Every production of the triple grammar of $M$ and $T_0$ is of
one of two kinds. Either it is a start production $S \to (q_0, Z_0, q)$ for some state $q$,
where $S$ is the initial nonterminal; or there are states $p$ and $r$, a stack symbol $\gamma$,
an input $a$ that is a letter or $\varepsilon$, a transition of $M$ from $p$ on $a$ popping
$\gamma$ that moves to $r$ and pushes $\gamma_1 \cdots \gamma_k$, and states
$s_1, \dots, s_k$ such that, writing $s_0 = r$, the production is
$$(p, \gamma, s_k) \to a\,(s_0, \gamma_1, s_1)(s_1, \gamma_2, s_2) \cdots (s_{k-1}, \gamma_k, s_k)$$
where $a$ is omitted when it is $\varepsilon$ (for $k = 0$ the production is
$(p, \gamma, r) \to a$). -/
theorem cases_of_mem_rules {r : ContextFreeRule T (Option (σ × Γ × σ))}
    (hr : r ∈ (pdaGrammar M T₀).rules) :
    (∃ q : σ, r = ⟨none,
      [Symbol.nonterminal (some (M.start, M.startStack, q))]⟩) ∨
    (∃ (p : σ) (γ : Γ) (opt : Option T) (r₀ : σ) (εs : List Γ) (ss : List σ),
      (r₀, εs) ∈ M.step p opt γ ∧ ss.length = εs.length ∧
        r = stepRule p γ opt r₀ εs ss) := by
  obtain (h | h) := Finset.mem_union.mp hr
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨q, hq.symm⟩
  · obtain ⟨p, -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨γ, -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨opt, -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨y, hstep, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ss, hss, hr'⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨p, γ, opt, y.1, y.2, ss, hstep, mem_stateLists.mp hss,
      hr'.symm⟩

/-- Let `M` have finite state and stack alphabets and `T₀` be a finite set of letters.
Suppose `α` yields `w` in the triple grammar for `M` and `T₀`, and consists of the terminals
of `t` followed by the chain for `δs` along `p :: ss`, with `ss.length = δs.length`.
Then `w` starts with `t`, and `M` consumes the remaining input while emptying `δs` from `p`
to the last state of `p :: ss`. -/
private theorem derives_of_yields_aux {α : List (Symbol T (pdaGrammar M T₀).NT)} {w : List T}
    (h : Yields (pdaGrammar M T₀) α w) : ∀ (t : List T) (δs : List Γ) (p : σ) (ss : List σ),
      α = t.map Symbol.terminal ++ chainForm δs (p :: ss) → ss.length = δs.length →
      ∃ w', w = t ++ w' ∧
        M.Derives ⟨p, w', δs⟩ ⟨(p :: ss).getLast (List.cons_ne_nil _ _), [], []⟩ := by
  induction h with
  | nil =>
    rintro (_ | _) (_ | _) p (_ | _) hα hlen <;> cases hα <;> cases hlen
    exact ⟨[], rfl, .refl⟩
  | terminal a _ ih =>
    rintro (_ | ⟨b, t⟩) δs p ss hα hlen
    · obtain ⟨_, h⟩ := nonterminal_of_mem_chainForm (hα ▸ List.mem_cons_self)
      cases h
    · obtain ⟨⟨⟩, hu⟩ := List.cons.inj hα
      obtain ⟨w', rfl, hder⟩ := ih t δs p ss hu hlen
      exact ⟨w', rfl, hder⟩
  | @nonterminal r hr u w₁ w₂ _ _ ihout ihrest =>
    rintro (_ | _) (_ | ⟨δ, δs⟩) p (_ | ⟨m, ss⟩) hα hlen
    -- A leading nonterminal forces an empty terminal prefix and a nonempty chain.
    case nil.cons.cons =>
      obtain ⟨hinput, hu⟩ := List.cons.inj hα
      obtain ⟨q, rfl⟩ | ⟨p', γ, opt, r₀, εs, ss', hmem, hlen', rfl⟩ :=
        cases_of_mem_rules hr <;> cases hinput
      obtain ⟨w₁', rfl, hder₁⟩ := ihout opt.toList εs r₀ ss' rfl hlen'
      obtain ⟨_, rfl, hder₂⟩ := ihrest [] δs _ ss hu (by simpa using hlen)
      have htail := (hder₁.append_input_stack w₂ δs).trans hder₂
      refine ⟨opt.toList ++ (w₁' ++ w₂), List.append_assoc .., ?_⟩
      cases opt with
      | none => exact .head (.epsilon hmem) htail
      | some a => exact .head (.consume hmem) htail
    all_goals cases hα

/-- A triple nonterminal yields exactly the words of the corresponding
emptying computations (forward direction). -/
private theorem derives_of_yields_triple {p q : σ} {γ : Γ} {w : List T}
    (h : Yields (pdaGrammar M T₀)
      [Symbol.nonterminal (some (p, γ, q))] w) :
    M.Derives ⟨p, w, [γ]⟩ ⟨q, [], []⟩ := by
  obtain ⟨_, rfl, hder⟩ := derives_of_yields_aux h [] [γ] p [q] rfl rfl
  exact hder

/-- One step of the backward simulation. Let `M` have finite state and stack alphabets.
Suppose `M` has a transition from `p` on `opt` (either no letter or a letter of `T₀`)
popping `δ` that moves to `r` and pushes `εs`, and some chain form of `εs ++ δs₀` along
`length (εs ++ δs₀) + 1` states from `r` to `q` yields `w` in `pdaGrammar M T₀`. Then some
chain form of `δ :: δs₀` along `length δs₀ + 2` states from `p` to `q` yields
`opt.toList ++ w` in `pdaGrammar M T₀`. -/
private theorem yields_chain_cons_of_step {p r q : σ} {δ : Γ} {opt : Option T}
    {εs δs₀ : List Γ} {w : List T}
    (hopt : opt = none ∨ ∃ a ∈ T₀, opt = some a)
    (hmem : (r, εs) ∈ M.step p opt δ)
    (h : ∃ ss, ss.length = (εs ++ δs₀).length ∧
      (r :: ss).getLast (List.cons_ne_nil _ _) = q ∧
      Yields (pdaGrammar M T₀) (chainForm (εs ++ δs₀) (r :: ss)) w) :
    ∃ ss, ss.length = (δ :: δs₀).length ∧ (p :: ss).getLast (List.cons_ne_nil _ _) = q ∧
      Yields (pdaGrammar M T₀) (chainForm (δ :: δs₀) (p :: ss)) (opt.toList ++ w) := by
  obtain ⟨ss, hlen, rfl, hY⟩ := h
  obtain ⟨ss₁, ss₂, h₁, h₂, hlast, hsplit⟩ := chainForm_append_split εs δs₀ r ss hlen
  rw [hsplit] at hY
  obtain ⟨w₁, w₂, rfl, hY₁, hY₂⟩ := Yields.append_inv hY
  refine ⟨_ :: ss₂, by simp [h₂], hlast.symm, ?_⟩
  rw [← List.append_assoc]
  refine Yields.nonterminal (mem_rules_step hopt hmem h₁) ?_ hY₂
  cases opt with
  | none => exact hY₁
  | some a => exact .terminal a hY₁

/-- Suppose `M` has finite state and stack alphabets and its transitions consume no letter
outside the finite set `T₀`. If `M` consumes `w` while emptying `δs` from `p` to `q`, then
in the triple grammar for `M` and `T₀` a chain for `δs` yields `w` along a list of states
from `p` to `q` with one state after `p` per stack symbol. -/
private theorem yields_chain_of_derives
    (hT : ∀ (p : σ) (a : T) (γ : Γ), a ∉ T₀ → M.step p (some a) γ = ∅)
    {p q : σ} {w : List T} {δs : List Γ} (h : M.Derives ⟨p, w, δs⟩ ⟨q, [], []⟩) :
    ∃ ss, ss.length = δs.length ∧ (p :: ss).getLast (List.cons_ne_nil _ _) = q ∧
      Yields (pdaGrammar M T₀) (chainForm δs (p :: ss)) w := by
  generalize hc : (⟨p, w, δs⟩ : PDA.Config T σ Γ) = c at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing p w δs with
  | refl =>
    cases hc
    exact ⟨[], rfl, rfl, .nil⟩
  | head hstep _ ih =>
    subst hc
    cases hstep with
    | epsilon hmem => exact yields_chain_cons_of_step (.inl rfl) hmem (ih rfl)
    | @consume _ _ a _ γ _ _ hmem =>
      have ha : a ∈ T₀ := by
        by_contra ha
        simp [hT p a γ ha] at hmem
      exact yields_chain_cons_of_step (.inr ⟨a, ha, rfl⟩) hmem (ih rfl)

/-- A triple nonterminal yields exactly the words of the corresponding
emptying computations (backward direction). -/
private theorem yields_triple_of_derives
    (hT : ∀ (p : σ) (a : T) (γ : Γ), a ∉ T₀ → M.step p (some a) γ = ∅)
    {p q : σ} {γ : Γ} {w : List T}
    (h : M.Derives ⟨p, w, [γ]⟩ ⟨q, [], []⟩) :
    Yields (pdaGrammar M T₀) [Symbol.nonterminal (some (p, γ, q))] w := by
  obtain ⟨ss, hlen, rfl, hY⟩ := yields_chain_of_derives hT h
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact hY

/-- Inversion for yields from a single nonterminal. -/
private theorem exists_of_yields_single {A : (pdaGrammar M T₀).NT}
    {w : List T}
    (h : Yields (pdaGrammar M T₀) [Symbol.nonterminal A] w) :
    ∃ r : ContextFreeRule T (Option (σ × Γ × σ)),
      r ∈ (pdaGrammar M T₀).rules ∧ r.input = A ∧
        Yields (pdaGrammar M T₀) r.output w := by
  cases h with
  | nonterminal hr hout hrest =>
    cases hrest
    exact ⟨_, hr, rfl, by simpa using hout⟩

/-- **The triple grammar generates the accepted language.** Let $M$ be a pushdown automaton with
a finite set of states and a finite stack alphabet, and let $T_0$ be a finite set of input
letters such that $M$ has no transition, from any state and popping any stack symbol, that
consumes a letter outside $T_0$. Then the language generated by the triple grammar of $M$ and
$T_0$ equals the language accepted by $M$ by empty stack. -/
theorem PDA.pdaGrammar_language
    (hT : ∀ (p : σ) (a : T) (γ : Γ), a ∉ T₀ → M.step p (some a) γ = ∅) :
    (pdaGrammar M T₀).language = M.accepts := by
  ext w
  constructor
  · intro hw
    obtain ⟨r, hr, hrinput, hout⟩ :=
      exists_of_yields_single (mem_language_iff_yields.mp hw)
    obtain (hstart | hstep) := cases_of_mem_rules hr
    · obtain ⟨q, hr'⟩ := hstart
      rw [hr'] at hout
      exact ⟨q, derives_of_yields_triple hout⟩
    · obtain ⟨p, γ, opt, r₀, εs, ss, -, -, hr'⟩ := hstep
      have hnone : r.input = none := hrinput
      rw [hr', stepRule_input] at hnone
      cases hnone
  · intro hw
    rw [PDA.mem_accepts] at hw
    obtain ⟨q, hder⟩ := hw
    apply mem_language_iff_yields.mpr
    exact yields_of_rule mem_rules_start (yields_triple_of_derives hT hder)

omit [Fintype σ] [Fintype Γ] in
/-- **Finite pushdown automata accept context-free languages.** Let $M$ be a pushdown automaton
with a finite set of states and a finite stack alphabet, and suppose that there is a finite set
$T_0$ of input letters such that $M$ has no transition, from any state and popping any stack
symbol, that consumes a letter outside $T_0$. Then the language accepted by $M$ by empty stack
is context-free. -/
theorem PDA.isContextFree_accepts [Finite σ] [Finite Γ]
    (hT : ∀ (p : σ) (a : T) (γ : Γ), a ∉ T₀ → M.step p (some a) γ = ∅) :
    M.accepts.IsContextFree := by
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype Γ := Fintype.ofFinite Γ
  exact ⟨pdaGrammar M T₀, PDA.pdaGrammar_language hT⟩

/-- **Context-free languages are exactly the languages of finite pushdown automata.** A language
$L$ over an alphabet $T$ is context-free if and only if there are a pushdown automaton $M$ over
$T$ with a finite set of states and a finite stack alphabet, and a finite set $T_0$ of input
letters such that $M$ has no transition, from any state and popping any stack symbol, that
consumes a letter outside $T_0$, for which the language accepted by $M$ by empty stack is $L$.

Here the alphabet, the states and the stack alphabet are types in the lowest universe. -/
theorem isContextFree_iff_exists_pda_accepts {T : Type} {L : Language T} :
    L.IsContextFree ↔ ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ)
      (M : PDA T σ Γ),
      (∃ T₀ : Finset T, ∀ (p : σ) (a : T) (γ : Γ), a ∉ T₀ →
        M.step p (some a) γ = ∅) ∧ M.accepts = L := by
  constructor
  · intro hL
    obtain ⟨g, rfl⟩ := hL
    classical
    let Γ₀ : Finset (Symbol T g.NT) :=
      insert (Symbol.nonterminal g.initial)
        (g.rules.biUnion fun r => r.output.toFinset)
    have hstart : (cfgPDA g).startStack ∈ Γ₀ :=
      Finset.mem_insert_self _ _
    have hclosed : (cfgPDA g).ClosedUnder Γ₀ := by
      intro q opt γ hγ y hy γ' hγ'
      cases q
      have hy' : y ∈ cfgStep g () opt γ := hy
      cases opt with
      | none =>
        cases γ with
        | terminal b => simp [cfgStep] at hy'
        | nonterminal A =>
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
          exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr
              ⟨r, (Finset.mem_filter.mp hr).1, List.mem_toFinset.mpr hγ'⟩)
      | some a =>
        cases γ with
        | nonterminal A => simp [cfgStep] at hy'
        | terminal b =>
          simp only [cfgStep] at hy'
          split at hy'
          swap
          · simp at hy'
          rename_i hab
          subst hab
          obtain rfl : y = ((), []) := Finset.mem_singleton.mp hy'
          exact absurd hγ' List.not_mem_nil
    refine ⟨Unit, {γ // γ ∈ Γ₀}, inferInstance, inferInstance,
      (cfgPDA g).restrict Γ₀ hstart hclosed, ⟨?_ , ?_⟩, ?_⟩
    · exact g.rules.biUnion fun r =>
        (r.output.filterMap fun s => match s with
          | Symbol.terminal a => some a
          | Symbol.nonterminal _ => none).toFinset
    · intro p a γ ha
      obtain ⟨γ₁, hγ₁⟩ := γ
      cases p
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      obtain ⟨pushed, hmem, -⟩ := PDA.mem_restrict_step.mp hy
      have hmem' : (y.1, pushed) ∈ cfgStep g () (some a) γ₁ := hmem
      cases γ₁ with
      | nonterminal A => simp [cfgStep] at hmem'
      | terminal b =>
        simp only [cfgStep] at hmem'
        split at hmem'
        · rename_i hab
          subst hab
          cases Finset.mem_insert.mp hγ₁ with
          | inl heq => cases heq
          | inr hmemΓ₀ =>
            obtain ⟨r, hr, hrout⟩ := Finset.mem_biUnion.mp hmemΓ₀
            exact ha (Finset.mem_biUnion.mpr ⟨r, hr,
              List.mem_toFinset.mpr (List.mem_filterMap.mpr
                ⟨Symbol.terminal a, List.mem_toFinset.mp hrout, rfl⟩)⟩)
        · simp at hmem'
    · rw [PDA.accepts_restrict, ContextFreeGrammar.cfgPDA_accepts]
  · rintro ⟨σ, Γ, hσ, hΓ, M, ⟨T₀, hT⟩, rfl⟩
    have := hσ
    have := hΓ
    exact PDA.isContextFree_accepts (M := M) (T₀ := T₀) hT

end Cslib.Language
