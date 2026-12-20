/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.NonClosure
public import CSLibExt.Computability.Languages.PEG.Language
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fin.VecNotation

/-!
# Closure properties of parsing expression languages

Two parsing expression grammars over the same terminal alphabet combine into one grammar that has
the rules of both, once their nonterminals are made disjoint; a start expression built from their
start expressions then gives the new grammar's language. This file defines the renaming of
nonterminals, the combined grammar, the grammar $A \leftarrow A$ and a grammar for
$a^n b^n c^n$, and states, with their proofs deferred:

* `Cslib.PEG.Grammar.closureProperties`: the start expression $\&e_S^1\,e_S^2$ gives the
  intersection of the two languages; when the first grammar is complete, $e_S^1 / e_S^2$ gives
  their union and $!e_S^1$ the complement of the first; and completeness cannot be dropped, by the
  grammar $A \leftarrow A$;
* `Cslib.PEG.anbncnGrammar_language`: the grammar for $a^n b^n c^n$ recognizes that language,
  which is not context-free, so parsing expression languages include languages that are not
  context-free.

## References

* [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
  (§3.4)][ford2004parsing].
-/

@[expose] public section

namespace Cslib.PEG

open scoped Cslib.PEG

/-- **Renaming nonterminals.** For a map `f` between nonterminal types, `e.mapNonterminal f` is
the parsing expression `e` with each nonterminal `A` replaced by `f A`; terminals, the empty
expression and the operators stay as they are. -/
def Expr.mapNonterminal {T N N' : Type*} (f : N → N') : Expr T N → Expr T N'
  | .epsilon => .epsilon
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)
  | .seq e₁ e₂ => .seq (e₁.mapNonterminal f) (e₂.mapNonterminal f)
  | .choice e₁ e₂ => .choice (e₁.mapNonterminal f) (e₂.mapNonterminal f)
  | .star e => .star (e.mapNonterminal f)
  | .not e => .not (e.mapNonterminal f)

variable {T : Type*} [Finite T]

/-- **The rules of two grammars together.** For grammars `G₁` and `G₂` over the same finite
terminal alphabet, `G₁.sumRules G₂` gives each nonterminal of the disjoint union `G₁.NT ⊕ G₂.NT`
its rule in `G₁` or in `G₂`, with the nonterminals of that rule renamed into the disjoint
union. -/
def Grammar.sumRules (G₁ G₂ : Grammar T) : G₁.NT ⊕ G₂.NT → Expr T (G₁.NT ⊕ G₂.NT) :=
  Sum.elim (fun A => (G₁.rules A).mapNonterminal Sum.inl)
    (fun B => (G₂.rules B).mapNonterminal Sum.inr)

/-- **The grammar with the rules of two grammars.** For grammars `G₁` and `G₂` over the same
finite terminal alphabet and an expression `e` over the disjoint union `G₁.NT ⊕ G₂.NT` of their
nonterminals, `G₁.sum G₂ e` has that disjoint union as its nonterminals, the rules
`G₁.sumRules G₂` of both grammars and the start expression `e`. -/
def Grammar.sum (G₁ G₂ : Grammar T) (e : Expr T (G₁.NT ⊕ G₂.NT)) : Grammar T where
  NT := G₁.NT ⊕ G₂.NT
  finiteNT := by
    have := G₁.finiteNT
    have := G₂.finiteNT
    infer_instance
  rules := G₁.sumRules G₂
  start := e

/-- **The grammar $A \leftarrow A$.** Over a finite terminal alphabet, the grammar with one
nonterminal $A$, the rule $A \leftarrow A$ and the start expression $A$. -/
def Grammar.selfLoop : Grammar T where
  NT := Unit
  rules := fun _ => .nonterminal ()
  start := .nonterminal ()

/-- **Closure properties of parsing expression languages.** Let $G_1$ and $G_2$ be parsing
expression grammars over the same finite terminal alphabet $V_T$, with start expressions $e_S^1$
and $e_S^2$. Make their nonterminals disjoint, as the disjoint union of the two nonterminal types,
and let $G'$ have both rule sets (`G₁.sum G₂ e`, with start expression $e$).

- With start expression $\&e_S^1\,e_S^2$, $G'$ recognizes $L(G_1) \cap L(G_2)$.
- If $G_1$ is complete, then with start expression $e_S^1 / e_S^2$ it recognizes
  $L(G_1) \cup L(G_2)$, and with start expression $!e_S^1$ it recognizes $V_T^* \setminus L(G_1)$.

Completeness of $G_1$ cannot be dropped. Let $G_1$ be the grammar $A \leftarrow A$, with start
expression $A$, and let $G_2$ have the start expression $\varepsilon$. Then $L(G_1)$ is empty and
$L(G_2)$ is $V_T^*$, but in $G'$ the expressions $!A$ and $A / \varepsilon$ handle no input, so
they recognize the empty language rather than $V_T^* \setminus L(G_1) = V_T^*$ and
$L(G_1) \cup L(G_2) = V_T^*$.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.4)][ford2004parsing], the theorem that parsing expression languages are closed under union,
intersection and complement, whose proof gives these three start expressions. The source states
the union and complement cases without the completeness hypothesis and does not give the
counterexample. -/
theorem_wanted Grammar.closureProperties :
    (∀ G₁ G₂ : Grammar T,
      (G₁.sum G₂ (.seq pegAnd(G₁.start.mapNonterminal .inl)
          (G₂.start.mapNonterminal .inr))).language = G₁.language ⊓ G₂.language ∧
      (G₁.Complete →
        (G₁.sum G₂ (.choice (G₁.start.mapNonterminal .inl)
            (G₂.start.mapNonterminal .inr))).language = G₁.language ⊔ G₂.language ∧
        (G₁.sum G₂ (.not (G₁.start.mapNonterminal .inl))).language = G₁.languageᶜ)) ∧
    ∀ G₂ : Grammar T, G₂.start = .epsilon →
      (Grammar.selfLoop : Grammar T).language = ⊥ ∧ G₂.language = ⊤ ∧
      (∀ x : List T,
        ¬ Handles (Grammar.selfLoop.sumRules G₂)
            (.not ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)) x ∧
        ¬ Handles (Grammar.selfLoop.sumRules G₂)
            (.choice ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)
              (G₂.start.mapNonterminal .inr)) x) ∧
      (Grammar.selfLoop.sum G₂
          (.not ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl))).language = ⊥ ∧
      (Grammar.selfLoop.sum G₂
          (.choice ((Grammar.selfLoop : Grammar T).start.mapNonterminal .inl)
            (G₂.start.mapNonterminal .inr))).language = ⊥

/-- **The rules of a grammar for $a^n b^n c^n$.** Over the terminals `0`, `1` and `2` of `Fin 3`,
for $a$, $b$ and $c$, and the nonterminals `0`, `1` and `2` of `Fin 3`, for $A$, $B$ and $D$, the
rules
$$A \leftarrow a A b / \varepsilon, \qquad B \leftarrow b B c / \varepsilon, \qquad
D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.,$$
where $.$, any terminal, is the prioritized choice `Expr.terminalChoice [0, 1, 2]` of the three
terminals. -/
def anbncnRules : Fin 3 → Expr (Fin 3) (Fin 3) :=
  ![.choice (.seq (.terminal 0) (.seq (.nonterminal 0) (.terminal 1))) .epsilon,
    .choice (.seq (.terminal 1) (.seq (.nonterminal 1) (.terminal 2))) .epsilon,
    .seq pegAnd(.seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1))))
      (.seq (.star (.terminal 0))
        (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))]

/-- **A grammar for $a^n b^n c^n$.** The grammar over the terminals of `Fin 3` with the
nonterminals of `Fin 3`, the rules `anbncnRules` and the start expression $D$ (the nonterminal
`2`). -/
def anbncnGrammar : Grammar (Fin 3) where
  NT := Fin 3
  rules := anbncnRules
  start := .nonterminal 2

/-- **Parsing expression languages include languages that are not context-free.** Over the
terminals $a$, $b$ and $c$ (`0`, `1` and `2` of `Fin 3`), the grammar with the rules
$$A \leftarrow a A b / \varepsilon, \qquad B \leftarrow b B c / \varepsilon, \qquad
D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.$$
and the start expression $D$ (`anbncnGrammar`) recognizes $\{a^n b^n c^n \mid n \ge 0\}$
(`Cslib.Language.anbncnLang`). The predicate $\&(A\,!(a / b))$ succeeds exactly on the inputs
that begin with $a^n b^n$, for some $n \ge 0$, followed by neither $a$ nor $b$, and on such an input
$a^n b^n y$ the expression $a^* B\,!.$ succeeds exactly when $y$ is $c^n$. As $a^n b^n c^n$ is not
context-free, the class of parsing expression languages includes languages that are not
context-free.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.4)][ford2004parsing], the theorem that the class of parsing expression languages includes
non-context-free languages, whose proof gives a grammar for $a^n b^n c^n$. The source's grammar
has the predicate $\&(A\,!b)$, which also accepts the input $a$; the grammar here corrects it to
$\&(A\,!(a / b))$. The source does not prove that its grammar recognizes $a^n b^n c^n$. -/
theorem_wanted anbncnGrammar_language :
    (∀ x : List (Fin 3),
      Matches anbncnRules pegAnd(.seq (.nonterminal 0) (.not (.choice (.terminal 0) (.terminal 1))))
          x ↔
        ∃ (n : ℕ) (y : List (Fin 3)), x = List.replicate n 0 ++ List.replicate n 1 ++ y ∧
          y.head? ≠ some 0 ∧ y.head? ≠ some 1) ∧
    (∀ (n : ℕ) (y : List (Fin 3)), y.head? ≠ some 0 → y.head? ≠ some 1 →
      (Matches anbncnRules
          (.seq (.star (.terminal 0))
            (.seq (.nonterminal 1) (.not (Expr.terminalChoice [0, 1, 2]))))
          (List.replicate n 0 ++ List.replicate n 1 ++ y) ↔
        y = List.replicate n 2)) ∧
    anbncnGrammar.language = Cslib.Language.anbncnLang ∧
    ∃ L : Language (Fin 3), IsParsingExpressionLanguage L ∧ ¬ L.IsContextFree

end Cslib.PEG
