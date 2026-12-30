/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Indexed counter grammars with R-mode derivations

An indexed counter grammar attaches to every nonterminal of a sentential form a word over the
counter alphabet `{γ, #}`. In R-mode a derivation step rewrites the leftmost nonterminal, and the
counter is a single global counter: in a step by a production of form (T1), what remains of the
counter word of the rewritten nonterminal is appended to the counter word of the first
nonterminal of the new sentential form.

## Main definitions

* `CounterSymbol`: the counter symbol `γ` and the bottom marker `#`.
* `Item`, `SententialForm`: the letters of sentential forms, and sentential forms.
* `appendCounter`: the operation `Θ :R δ` on sentential forms.
* `Production`, `IndexedCounterGrammar`: productions of the forms (S1), (S2), (T1) and (T2), and
  grammars.
* `IndexedCounterGrammar.Step`, `IndexedCounterGrammar.languageR`: an R-mode derivation step and
  the language `L_R(G)`.

## References

* [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*][herrmann2024global]
-/

public section

namespace Cslib.Language

open Relation

namespace IndexedCounterGrammar

/-- **Counter symbols.** The counter alphabet `I = {γ, #}`: the counter symbol `γ` and the
bottom marker `#`. It is a type of its own, so neither symbol is a nonterminal or a terminal.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
inductive CounterSymbol where
  /-- The counter symbol `γ`. -/
  | gamma
  /-- The bottom marker `#`. -/
  | bottom

/-- **Letters of sentential forms.** For nonterminals `N` and terminals `T`, a letter of a
sentential form is a terminal, or a nonterminal followed by its counter word, a word over
`{γ, #}`. A sentential form, a word in `(N I* ∪ T)*`, is a list of letters.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
inductive Item (N T : Type*) where
  /-- A terminal. -/
  | terminal (a : T)
  /-- A nonterminal followed by its counter word. -/
  | nonterminal (A : N) (β : List CounterSymbol)

/-- **Appending a counter word.** For a sentential form `Θ = u₁ B₁ β₁ u₂ B₂ β₂ ⋯ uₙ Bₙ βₙ uₙ₊₁`
and a word `δ` over `{γ, #}`, the sentential form `Θ :R δ = u₁ B₁ β₁ δ u₂ B₂ β₂ ⋯ uₙ Bₙ βₙ uₙ₊₁`:
`δ` is appended to the counter word of the first nonterminal, and `Θ :R δ = Θ` when `Θ` has no
nonterminal.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
def appendCounter {N T : Type*} : List (Item N T) → List CounterSymbol → List (Item N T)
  | [], _ => []
  | .terminal a :: θ, δ => .terminal a :: appendCounter θ δ
  | .nonterminal B β :: θ, δ => .nonterminal B (β ++ δ) :: θ

/-- Appending a counter word to the empty sentential form gives the empty sentential form. -/
@[simp] theorem appendCounter_nil {N T : Type*} (δ : List CounterSymbol) :
    appendCounter ([] : List (Item N T)) δ = [] := by
  rw [appendCounter]

/-- A leading terminal is kept, and the counter word goes on to the rest. -/
@[simp] theorem appendCounter_terminal {N T : Type*} (a : T) (θ : List (Item N T))
    (δ : List CounterSymbol) :
    appendCounter (.terminal a :: θ) δ = .terminal a :: appendCounter θ δ := by
  rw [appendCounter]

/-- The counter word is appended to the counter word of a leading nonterminal. -/
@[simp] theorem appendCounter_nonterminal {N T : Type*} (B : N) (β : List CounterSymbol)
    (θ : List (Item N T)) (δ : List CounterSymbol) :
    appendCounter (.nonterminal B β :: θ) δ = .nonterminal B (β ++ δ) :: θ := by
  rw [appendCounter]

/-- **Productions.** The productions of an indexed counter grammar with nonterminals `N` besides
the initial nonterminal `S`, and terminals `T`, of the forms named as in the source:

* (S1) `S → A#` and (S2) `S → ε`;
* (T1) `A g → Θ` for a sentential form `Θ`, where `g` is `γ` or empty;
* (T2) `A # → u₁ B₁ β₁ # Θ` for a terminal word `u₁`, a nonterminal `B₁`, a word `β₁` over
  `{γ, #}` and a sentential form `Θ`; that is, `A # → u₁ B₁ β₁ # u₂ B₂ β₂ ⋯ uₙ Bₙ βₙ uₙ₊₁` with
  `n ≥ 1`. That `#` occurs only once in the right-hand side is a condition on the grammar
  (`IndexedCounterGrammar.bottom_once`).

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
inductive Production (N T : Type*) where
  /-- (S1) `S → A#`. -/
  | startNonterminal (A : N)
  /-- (S2) `S → ε`. -/
  | startEmpty
  /-- (T1) `A g → Θ`, with `g = γ` when `pop` is true and `g` empty otherwise. -/
  | anyCounter (A : N) (pop : Bool) (Θ : List (Item N T))
  /-- (T2) `A # → u₁ B₁ β₁ # Θ`. -/
  | atBottom (A : N) (u₁ : List T) (B₁ : N) (β₁ : List CounterSymbol) (Θ : List (Item N T))

/-- **Sentential forms.** A sentential form of a derivation: the initial nonterminal `S`, or a
word in `(N I* ∪ T)*`, a list of letters.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
inductive SententialForm (N T : Type*) where
  /-- The initial nonterminal `S`. -/
  | start
  /-- A word in `(N I* ∪ T)*`. -/
  | form (Θ : List (Item N T))

end IndexedCounterGrammar

open IndexedCounterGrammar in
/-- **Indexed counter grammars.** A grammar `G = (N ∪ {S}, T, P, S)` of this kind has finite sets
`N` of nonterminals and `T` of terminals, the initial nonterminal `S`, and a finite set `P` of
productions. Here `N` and `T` are types and `S` is not a value of either, so the three are
disjoint. In a production of form (T2) the bottom marker `#` occurs only once, after `β₁`. The
source calls `N` and `T` sets; that they are finite follows the ATLAS roadmap page *Indexed
counter grammars with R-mode derivations*.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(§5.1, p. 10; Appendix C.1 and its footnote 3)][herrmann2024global], who recall the definition
from J. Duske, M. Middendorf and R. Parchmann, *Indexed counter languages*, RAIRO – Theoretical
Informatics and Applications 26(1) (1992), pp. 93–113, Section 5 (not read; unverified), and whose
footnote 3 corrects the form of (T2) productions given there. -/
structure IndexedCounterGrammar (N T : Type*) where
  /-- There are finitely many nonterminals besides `S`. -/
  finiteNonterminals : Finite N
  /-- There are finitely many terminals. -/
  finiteTerminals : Finite T
  /-- The productions. -/
  productions : Set (Production N T)
  /-- There are finitely many productions. -/
  finite_productions : productions.Finite
  /-- In a production of form (T2), the bottom marker `#` occurs only after `β₁`. -/
  bottom_once : ∀ A u₁ B₁ β₁ Θ, Production.atBottom A u₁ B₁ β₁ Θ ∈ productions →
    CounterSymbol.bottom ∉ β₁ ∧ ∀ B β, Item.nonterminal B β ∈ Θ → CounterSymbol.bottom ∉ β

namespace IndexedCounterGrammar

variable {N T : Type*}

/-- **R-mode derivation steps.** One step `Θ' ⇒_R Θ''` of an R-mode derivation of `G`, which
rewrites the leftmost nonterminal:

* `S ⇒_R A#` for a production `S → A#`, and `S ⇒_R ε` for a production `S → ε`;
* for a production `A g → Θ` of form (T1), `w A g ω Θ₁ ⇒_R w (Θ Θ₁ :R ω)` for every terminal
  word `w`, word `ω ∈ γ*#` and sentential form `Θ₁`: the counter word after `A` is `g ω`, the
  occurrence of `g` is removed, and `ω` passes to the first nonterminal of `Θ Θ₁`, or is
  discarded when `Θ Θ₁` has no nonterminal;
* for a production `A # → u₁ B₁ β₁ # Θ` of form (T2), `w A # Θ₁ ⇒_R w u₁ B₁ β₁ # Θ Θ₁` for every
  terminal word `w` and sentential form `Θ₁`.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
inductive Step (G : IndexedCounterGrammar N T) :
    SententialForm N T → SententialForm N T → Prop where
  /-- A production `S → A#`. -/
  | startNonterminal {A : N} (h : Production.startNonterminal A ∈ G.productions) :
      Step G .start (.form [.nonterminal A [.bottom]])
  /-- A production `S → ε`. -/
  | startEmpty (h : Production.startEmpty ∈ G.productions) : Step G .start (.form [])
  /-- A production `A g → Θ` of form (T1), at a counter word `g γᵏ #`. -/
  | anyCounter {A : N} {pop : Bool} {Θ : List (Item N T)}
      (h : Production.anyCounter A pop Θ ∈ G.productions) (w : List T) (k : ℕ)
      (Θ₁ : List (Item N T)) :
      Step G
        (.form (w.map .terminal ++
          .nonterminal A ((if pop then [.gamma] else []) ++
            (List.replicate k .gamma ++ [.bottom])) :: Θ₁))
        (.form (w.map .terminal ++ appendCounter (Θ ++ Θ₁) (List.replicate k .gamma ++ [.bottom])))
  /-- A production `A # → u₁ B₁ β₁ # Θ` of form (T2), at the counter word `#`. -/
  | atBottom {A B₁ : N} {u₁ : List T} {β₁ : List CounterSymbol} {Θ : List (Item N T)}
      (h : Production.atBottom A u₁ B₁ β₁ Θ ∈ G.productions) (w : List T)
      (Θ₁ : List (Item N T)) :
      Step G (.form (w.map .terminal ++ .nonterminal A [.bottom] :: Θ₁))
        (.form (w.map .terminal ++
          (u₁.map .terminal ++ .nonterminal B₁ (β₁ ++ [.bottom]) :: Θ) ++ Θ₁))

/-- **The R-mode language.** The language `L_R(G)` of the terminal words `w` with `S ⇒*_R w`.

Source: [L. Herrmann and R. Mörbitz, *Global one-counter tree automata*
(Appendix C.1)][herrmann2024global]. -/
def languageR (G : IndexedCounterGrammar N T) : Set (List T) :=
  {w | ReflTransGen (Step G) .start (.form (w.map .terminal))}

/-- A terminal word is in `L_R(G)` exactly when it is derivable from `S` in R-mode. -/
theorem mem_languageR {G : IndexedCounterGrammar N T} {w : List T} :
    w ∈ G.languageR ↔ ReflTransGen (Step G) .start (.form (w.map .terminal)) := by
  rw [languageR]
  exact Iff.rfl

end IndexedCounterGrammar

end Cslib.Language
