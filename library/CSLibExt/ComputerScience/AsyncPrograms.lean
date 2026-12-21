/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Parikh
public import Mathlib.Basic.Finite.Sum

/-!
# Asynchronous programs with cancel

An asynchronous program has finitely many global states, recursive handlers whose words form
context-free languages, and a multiset of pending handler instances. Dispatching a pending handler
runs one of its words to completion: the global state follows a regular grammar along the word,
and every handler name in the word is posted. With cancel, a word may also contain a cancel
symbol for a handler, which removes every instance of that handler pending at that point.

Multisets of handler names are functions `H → ℕ`, as in the source, so `m ⊕ m'` is `m + m'` and
the one-element multiset `⟦σ⟧` is `Pi.single σ 1`. Each letter of a handler word is a post, a
cancel or an internal action. Taking the letters as a sum type makes these alphabets pairwise
disjoint. As in the source, every alphabet is finite and nonempty.

## Main definitions

* `Cslib.AsyncPrograms.AsyncProgram`: an asynchronous program over a letter alphabet.
* `Cslib.AsyncPrograms.Reachable`, `Cslib.AsyncPrograms.GlobalStateReachable`,
  `Cslib.AsyncPrograms.IsBounded`, `Cslib.AsyncPrograms.HasInfiniteRun`: the configuration
  reachability, safety, boundedness and non-termination problems of a transition relation.
* `Cslib.AsyncPrograms.ProgramSemantics`: the transitions, initial configuration and problems of
  a program.
* `Cslib.AsyncPrograms.asyncProgramSemantics`: the semantics of asynchronous programs without
  and with cancel.

## References

* P. Ganty and R. Majumdar, *Algorithmic verification of asynchronous programs*, ACM TOPLAS
  34(1), Article 6, 2012 (arXiv:1011.0551v3): Sections 3.2, 4.1, 4.4, 6.1 and 7.1.
-/

@[expose] public section

namespace Cslib.AsyncPrograms

open Cslib.Language

/-- **Letters of an asynchronous program with cancel.** Over handler names $\Sigma$ and internal
actions $\Sigma_i$, the alphabet $\Gamma = \Sigma_i \cup \Sigma \cup \bar\Sigma$ has a post
letter $\sigma$ and a cancel letter $\bar\sigma$ for each handler name $\sigma$, and a letter for
each internal action; the three kinds of letters are pairwise distinct. -/
inductive CancelLetter (H I : Type) where
  /-- The letter $\sigma$: post an instance of the handler $\sigma$. -/
  | post (σ : H)
  /-- The letter $\bar\sigma$: remove every pending instance of the handler $\sigma$. -/
  | cancel (σ : H)
  /-- An internal action. -/
  | internal (a : I)
  deriving DecidableEq

instance {H I : Type} [Finite H] [Finite I] : Finite (CancelLetter H I) :=
  Finite.of_injective
    (fun
      | .post σ => (Sum.inl σ : H ⊕ H ⊕ I)
      | .cancel σ => Sum.inr (Sum.inl σ)
      | .internal a => Sum.inr (Sum.inr a))
    (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

/-- **Asynchronous program.** An asynchronous program $(D, \Sigma, \Sigma_i, (L_\sigma)_{\sigma \in
\Sigma}, R, d_0, \mathbf{m}_0)$ over a finite set $D$ of global states, a finite nonempty set
$\Sigma$ of handler names and a finite alphabet $\Gamma$ of letters consists of a context-free
language $L_\sigma$ over $\Gamma$ for each handler name $\sigma$, the words the handler can execute
(the source generates them all from one context-free grammar $G$, as the languages of its
nonterminals $X_\sigma$); a regular grammar $R$ over $\Gamma$ whose nonterminals are the global
states, given by its finite set of productions, each of the form $d \to a \cdot d'$ or $d \to
\varepsilon$; an initial global state $d_0$; and an initial multiset $\mathbf{m}_0$ of pending
handler instances.

A program without cancel takes $\Gamma = \Sigma \cup \Sigma_i$ (the sum `H ⊕ I`); a program with
cancel takes $\Gamma = \Sigma_i \cup \Sigma \cup \bar\Sigma$ (`CancelLetter H I`). -/
structure AsyncProgram (D H Γ : Type) [Finite D] [Finite H] [Nonempty H] [Finite Γ] where
  /-- The language $L_\sigma$ of the words the handler $\sigma$ can execute. -/
  handlerLanguage : H → Language Γ
  /-- Every handler language is context-free. -/
  handlerLanguage_isContextFree : ∀ σ, (handlerLanguage σ).IsContextFree
  /-- The productions of the regular grammar $R$, whose nonterminals are the global states. -/
  transitions : Finset (ContextFreeRule Γ D)
  /-- Every production of $R$ has the form $d \to a \cdot d'$ or $d \to \varepsilon$. -/
  regular : ∀ r ∈ transitions,
    r.output = [] ∨ ∃ (a : Γ) (d' : D), r.output = [Symbol.terminal a, Symbol.nonterminal d']
  /-- The initial global state $d_0$. -/
  initState : D
  /-- The initial multiset $\mathbf{m}_0$ of pending handler instances. -/
  initPending : H → ℕ

namespace AsyncProgram

variable {D H Γ : Type} [Finite D] [Finite H] [Nonempty H] [Finite Γ]

/-- **Regular grammar of an asynchronous program.** The regular grammar $R$ of an asynchronous
program, as a context-free grammar whose nonterminals are the global states (with the initial
global state as start symbol). -/
def regularGrammar (P : AsyncProgram D H Γ) : ContextFreeGrammar Γ :=
  ⟨D, P.initState, P.transitions⟩

/-- **Global-state derivation.** For global states $d, d'$ and a word $w$ over $\Gamma$,
$d \Rightarrow_R^* w \cdot d'$: the regular grammar $R$ derives the sentential form $w \cdot d'$
from $d$ in zero or more steps. -/
def StateDerives (P : AsyncProgram D H Γ) (d : D) (w : List Γ) (d' : D) : Prop :=
  P.regularGrammar.Derives [Symbol.nonterminal d]
    (w.map Symbol.terminal ++ [Symbol.nonterminal d'])

/-- **Words of a dispatch.** The words $w \in L_\sigma$ with $d \Rightarrow_R^* w \cdot d'$: the
words the handler $\sigma$ can execute when dispatched in the global state $d$ so that the global
state becomes $d'$. -/
def dispatchLanguage (P : AsyncProgram D H Γ) (σ : H) (d d' : D) : Language Γ :=
  {w | w ∈ P.handlerLanguage σ ∧ P.StateDerives d w d'}

/-- **Initial configuration.** The initial configuration $(d_0, \mathbf{m}_0)$ of an asynchronous
program. -/
def init (P : AsyncProgram D H Γ) : D × (H → ℕ) :=
  (P.initState, P.initPending)

end AsyncProgram

variable {D H I : Type}

/-- **Reachable configurations.** For a labelled transition relation on configurations and an
initial configuration $c_0$, a configuration $c$ is reachable when some finite run (a finite
sequence of transitions) leads from $c_0$ to $c$. -/
def Reachable {C : Type} (step : H → C → C → Prop) (c₀ c : C) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ σ, step σ x y) c₀ c

/-- **Global-state reachability (safety).** For a labelled transition relation on configurations
$(d, \mathbf{m})$ and an initial configuration, the global state $d$ is reachable when some
configuration $(d, \mathbf{m})$ is reachable. -/
def GlobalStateReachable (step : H → D × (H → ℕ) → D × (H → ℕ) → Prop)
    (c₀ : D × (H → ℕ)) (d : D) : Prop :=
  ∃ m : H → ℕ, Reachable step c₀ (d, m)

/-- **Boundedness.** A labelled transition relation with an initial configuration is bounded when
its set of reachable configurations is finite. -/
def IsBounded {C : Type} (step : H → C → C → Prop) (c₀ : C) : Prop :=
  {c | Reachable step c₀ c}.Finite

/-- **Non-termination.** A labelled transition relation with an initial configuration $c_0$ has
an infinite run when there is an infinite sequence of transitions
$c_0 \xrightarrow{\sigma_0} c_1 \xrightarrow{\sigma_1} c_2 \cdots$. -/
def HasInfiniteRun {C : Type} (step : H → C → C → Prop) (c₀ : C) : Prop :=
  ∃ c : ℕ → C, c 0 = c₀ ∧ ∀ n, ∃ σ, step σ (c n) (c (n + 1))

/-- **Semantics of an asynchronous program.** The data an asynchronous program determines on its
configurations $(d, \mathbf{m}) \in D \times \mathbb{M}[\Sigma]$: its labelled transition
relation $\xrightarrow{\sigma}$, its initial configuration, and the answers to its four
verification problems — safety (global state reachability) for each global state,
configuration reachability for each configuration, boundedness, and non-termination. -/
structure ProgramSemantics (D H : Type) where
  /-- The transitions $c \xrightarrow{\sigma} c'$. -/
  step : H → D × (H → ℕ) → D × (H → ℕ) → Prop
  /-- The initial configuration. -/
  init : D × (H → ℕ)
  /-- Safety: the global state $d$ is reachable. -/
  globalStateReachable : D → Prop
  /-- Configuration reachability: the configuration $(d, \mathbf{m})$ is reachable. -/
  configurationReachable : D × (H → ℕ) → Prop
  /-- Boundedness: the set of reachable configurations is finite. -/
  bounded : Prop
  /-- Non-termination: there is an infinite run. -/
  nonTerminating : Prop

/-- **Semantics generated by a transition relation.** The semantics $S$ has transitions `step`
and initial configuration $c_0$, and its problems are those of the runs (finite or infinite
sequences of transitions from $c_0$): a global state $d$ is reachable when some configuration
$(d, \mathbf{m})$ is reachable, a configuration is reachable when a finite run ends in it, $S$ is
bounded when the set of reachable configurations is finite, and $S$ is non-terminating when
there is an infinite run. -/
def ProgramSemantics.IsGeneratedBy (S : ProgramSemantics D H)
    (step : H → D × (H → ℕ) → D × (H → ℕ) → Prop) (c₀ : D × (H → ℕ)) : Prop :=
  (∀ (σ : H) (c c' : D × (H → ℕ)), S.step σ c c' ↔ step σ c c') ∧ S.init = c₀ ∧
    (∀ d : D, S.globalStateReachable d ↔ GlobalStateReachable S.step S.init d) ∧
    (∀ c : D × (H → ℕ), S.configurationReachable c ↔ Reachable S.step S.init c) ∧
    (S.bounded ↔ IsBounded S.step S.init) ∧
    (S.nonTerminating ↔ HasInfiniteRun S.step S.init)

variable [Finite D] [Finite H] [Nonempty H] [Finite I] [Nonempty I] [DecidableEq H]
  [DecidableEq I]

/-- **Asynchronous programs and asynchronous programs with cancel.** Let $D$ be a finite set of
global states, $\Sigma$ a finite nonempty alphabet of handler names and $\Sigma_i$ a finite
nonempty alphabet of internal actions (the source takes every alphabet finite and nonempty).
Each asynchronous program, without or with cancel, has a semantics on configurations
$(d, \mathbf{m}) \in D \times \mathbb{M}[\Sigma]$, with initial configuration
$(d_0, \mathbf{m}_0)$, as follows.

* **Without cancel.** For $\mathcal{P} = (D, \Sigma, \Sigma_i, (L_\sigma), R, d_0, \mathbf{m}_0)$,
  with the handler languages $L_\sigma$ and $R$ over $\Sigma \cup \Sigma_i$, and
  $\sigma \in \Sigma$,
  $(d, \mathbf{m} \oplus \llbracket\sigma\rrbracket) \xrightarrow{\sigma}
  (d', \mathbf{m} \oplus \mathbf{m}')$ when some word $w \in (\Sigma \cup \Sigma_i)^*$ satisfies
  $w \in L_\sigma$, $d \Rightarrow_R^* w \cdot d'$ and
  $\mathbf{m}' = \Psi_\Sigma(w)$, the Parikh image of $w$ restricted to $\Sigma$.
* **With cancel.** For $\mathcal{P} = (D, \Sigma \cup \bar\Sigma, \Sigma_i, (L_\sigma), R, d_0,
  \mathbf{m}_0)$, with the handler languages $L_\sigma$ and $R$ over
  $\Gamma = \Sigma_i \cup \Sigma \cup \bar\Sigma$ and a cancel letter $\bar\sigma$ for each
  $\sigma \in \Sigma$,
  $(d, \mathbf{m} \oplus \llbracket\sigma\rrbracket) \xrightarrow{\sigma} (d', \mathbf{m}')$ when
  some word $w \in \Gamma^*$ satisfies $w \in L_\sigma$ and
  $d \Rightarrow_R^* w \cdot d'$, and for every $b \in \Sigma$: if $w = w_1 \bar b w_2$ with no
  $\bar b$ in $w_2$, then $\mathbf{m}'(b) = \Psi(w_2)(b)$; if $w$ contains no $\bar b$, then
  $\mathbf{m}'(b) = \mathbf{m}(b) + \Psi(w)(b)$. A cancel $\bar b$ so removes every instance of
  $b$ pending at that point of the execution.

In both cases a run is a finite or infinite sequence of transitions from the initial
configuration, and the semantics answers the problems: safety (is some configuration
$(d, \mathbf{m})$ reachable, for a given $d$?), configuration reachability (is a given
$(d, \mathbf{m})$ reachable?), boundedness (is the set of reachable configurations finite?) and
non-termination (is there an infinite run?).

Source: P. Ganty and R. Majumdar, *Algorithmic verification of asynchronous programs*,
ACM TOPLAS 34(1), Article 6, 2012 (arXiv:1011.0551v3), Section 4.1 (asynchronous programs),
Section 4.4 (Definitions 4.6 and 4.7) and Section 6.1 (the problems), and Section 7.1
(asynchronous programs with cancel and their problems). -/
def asyncProgramSemantics :
    (AsyncProgram D H (H ⊕ I) → ProgramSemantics D H) ×
      (AsyncProgram D H (CancelLetter H I) → ProgramSemantics D H) :=
  (fun P =>
    let step : H → D × (H → ℕ) → D × (H → ℕ) → Prop := fun σ c c' =>
      ∃ m m' : H → ℕ, c.2 = m + Pi.single σ 1 ∧ c'.2 = m + m' ∧
        ∃ v ∈ parikhImage (P.dispatchLanguage σ c.1 c'.1), m' = v ∘ Sum.inl
    ⟨step, P.init, GlobalStateReachable step P.init, Reachable step P.init,
      IsBounded step P.init, HasInfiniteRun step P.init⟩,
   fun P =>
    let step : H → D × (H → ℕ) → D × (H → ℕ) → Prop := fun σ c c' =>
      ∃ m : H → ℕ, c.2 = m + Pi.single σ 1 ∧
        ∃ w ∈ P.dispatchLanguage σ c.1 c'.1, ∀ b : H,
          (∀ w₁ w₂ : List (CancelLetter H I), w = w₁ ++ CancelLetter.cancel b :: w₂ →
            CancelLetter.cancel b ∉ w₂ → c'.2 b = parikhVector w₂ (CancelLetter.post b)) ∧
          (CancelLetter.cancel b ∉ w → c'.2 b = m b + parikhVector w (CancelLetter.post b))
    ⟨step, P.init, GlobalStateReachable step P.init, Reachable step P.init,
      IsBounded step P.init, HasInfiniteRun step P.init⟩)

end Cslib.AsyncPrograms
