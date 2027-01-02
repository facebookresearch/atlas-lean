/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import CSLibExt.Computability.Languages.ContextFree.Parikh

/-!
# Non-global Parikh tree automata

An $m$-dimensional non-global Parikh tree automaton builds a ranked tree from the root down. Each
transition sends a state and a counter vector in $\mathbb N^m$ to every child, the vectors are added
up along each path, and a leaf may be produced only where the vector accumulated on its path lies
in a fixed semilinear set.

## Main definitions

* `ParikhTreeTransition L Q m`: a transition $q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$.
* `ParikhTreeAutomaton L Q m`: an $m$-dimensional Parikh tree automaton over the ranked alphabet of
  function symbols of `L`, with states in `Q`.
* `ParikhTreeAutomaton.Produces A q w t`: the tree `t` is produced from the configuration
  $(q, w)$.
* `ParikhTreeAutomaton.language A`: the trees produced from the initial configuration
  $(q_0, \mathbf 0)$.

## Main statements

* `ParikhTreeAutomaton.produces_iff` and `ParikhTreeAutomaton.mem_language_iff`: the production
  rule and the language, unfolded.

## References

* [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§2, §4 and
  §4.1)][herrmann2024nonglobal]
-/

public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

/-- **Transition of a non-global Parikh tree automaton.** A transition
$q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ of an $m$-dimensional Parikh tree automaton over the
ranked alphabet of function symbols of `L`, with states in `Q`, consists of a state $q$, a symbol
$\sigma$ of rank $n$ (an $n$-ary function symbol of `L`), and for each child $i$ a state $q_i$ and
a counter vector $d_i \in \mathbb N^m$. When $n = 0$ it is a transition $q \to \sigma$ to a leaf.

Source: [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§4, the transitions,
p. 106, and §4.1, p. 107)][herrmann2024nonglobal], for the transitions without the reset
operation. -/
structure ParikhTreeTransition (L : Language) (Q : Type*) (m : ℕ) where
  /-- The state $q$ that the transition rewrites. -/
  source : Q
  /-- The rank $n$ of the symbol. -/
  rank : ℕ
  /-- The symbol $\sigma$, of rank `rank`. -/
  symbol : L.Functions rank
  /-- The state $q_i$ of the child `i`. -/
  childState : Fin rank → Q
  /-- The counter vector $d_i$ added on the way to the child `i`. -/
  childVector : Fin rank → Fin m → ℕ

/-- **Non-global Parikh tree automaton.** An $m$-dimensional (non-global) Parikh tree automaton
$\mathcal A = (Q, \Sigma, q_0, \Delta, C)$ over the finite ranked alphabet $\Sigma$ of function
symbols of `L` consists of a finite set `Q` of states with an initial state $q_0$, a finite set
$\Delta$ of transitions (`ParikhTreeTransition`) and a semilinear set $C \subseteq \mathbb N^m$
(`Cslib.Language.IsSemilinear`). Here `m` is an arbitrary natural number.

Source: [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§4, p. 106, and §4.1,
p. 107)][herrmann2024nonglobal], for $m \ge 1$, as the automata whose transitions use no reset
operation; the ATLAS roadmap page *Non-global Parikh tree automata*. -/
structure ParikhTreeAutomaton (L : Language) (Q : Type*) (m : ℕ) [Finite (Symbol L)] [Finite Q]
    where
  /-- The initial state $q_0$. -/
  init : Q
  /-- The set $\Delta$ of transitions. -/
  transitions : Set (ParikhTreeTransition L Q m)
  /-- The set of transitions is finite. -/
  finite_transitions : transitions.Finite
  /-- The set $C \subseteq \mathbb N^m$ that the vector of each path to a leaf must lie in. -/
  accepting : Set (Fin m → ℕ)
  /-- The set $C$ is semilinear. -/
  isSemilinear_accepting : Cslib.Language.IsSemilinear accepting

namespace ParikhTreeAutomaton

variable {L : Language} {Q : Type*} {m : ℕ} [Finite (Symbol L)] [Finite Q]

/-- **Trees produced from a configuration.** For a Parikh tree automaton `A`, a state `q` and a
counter vector `w`, `A.Produces q w t` says that the tree `t` is produced from the configuration
$(q, w)$; it is defined inductively: `t` is $\sigma(t_1, \ldots, t_n)$ for a transition
$q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ of `A` such that each $t_i$ is produced from
$(q_i, w + d_i)$, and, when $n = 0$, the vector `w` lies in the set $C$ of `A`.

Source: introduced here, for the computations of [L. Herrmann and J. Osterholzer, *Non-Global
Parikh Tree Automata* (§4, p. 106)][herrmann2024nonglobal], which rewrite a configuration $(q, w)$
by a transition $q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ with $n \ge 1$ into $\sigma$ with
children in the configurations $(q_i, w + d_i)$, and by a transition $q \to \alpha$ with $\alpha$
of rank $0$ into the leaf $\alpha$ only if $w \in C$. -/
inductive Produces (A : ParikhTreeAutomaton L Q m) : Q → (Fin m → ℕ) → L.Term Empty → Prop
  /-- A transition $q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ of `A` produces
  $\sigma(t_1, \ldots, t_n)$ from the configuration $(q, w)$ when each $t_i$ is produced from
  $(q_i, w + d_i)$ and, if $n = 0$, the vector $w$ lies in $C$.

  Source: [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§4, the derivation
  relation, p. 106)][herrmann2024nonglobal]. -/
  | step {τ : ParikhTreeTransition L Q m} (hτ : τ ∈ A.transitions) {w : Fin m → ℕ}
      {ts : Fin τ.rank → L.Term Empty} (hleaf : τ.rank = 0 → w ∈ A.accepting)
      (hchildren : ∀ i, Produces A (τ.childState i) (w + τ.childVector i) (ts i)) :
      Produces A τ.source w (.func τ.symbol ts)

/-- **Language of a non-global Parikh tree automaton.** The language $L(\mathcal A)$ of a Parikh
tree automaton `A` is the set of trees produced from the configuration $(q_0, \mathbf 0)$ of its
initial state and the zero vector.

Source: [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§4, the language
recognized by an automaton, p. 106)][herrmann2024nonglobal]. -/
def language (A : ParikhTreeAutomaton L Q m) : Set (L.Term Empty) :=
  {t | A.Produces A.init 0 t}

/-- **Unfolding the production rule.** A tree `t` is produced from the configuration $(q, w)$
exactly when there are a transition $\tau = q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ of `A` and
trees $t_1, \ldots, t_n$ such that $t = \sigma(t_1, \ldots, t_n)$, the vector `w` lies in the set
$C$ of `A` when $n = 0$, and each $t_i$ is produced from $(q_i, w + d_i)$.

Source: introduced here, for the computations of [L. Herrmann and J. Osterholzer, *Non-Global
Parikh Tree Automata* (§4, p. 106)][herrmann2024nonglobal]. -/
theorem produces_iff (A : ParikhTreeAutomaton L Q m) (q : Q) (w : Fin m → ℕ)
    (t : L.Term Empty) :
    A.Produces q w t ↔
      ∃ τ ∈ A.transitions, ∃ ts : Fin τ.rank → L.Term Empty, τ.source = q ∧
        t = .func τ.symbol ts ∧ (τ.rank = 0 → w ∈ A.accepting) ∧
          ∀ i, A.Produces (τ.childState i) (w + τ.childVector i) (ts i) := by
  constructor
  · rintro ⟨hτ, hleaf, hchildren⟩
    exact ⟨_, hτ, _, rfl, rfl, hleaf, hchildren⟩
  · rintro ⟨τ, hτ, ts, rfl, rfl, hleaf, hchildren⟩
    exact .step hτ hleaf hchildren

/-- **Unfolding the language.** A tree `t` lies in the language of `A` exactly when it is produced
from the configuration $(q_0, \mathbf 0)$.

Source: [L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata* (§4,
p. 106)][herrmann2024nonglobal]. -/
theorem mem_language_iff (A : ParikhTreeAutomaton L Q m) (t : L.Term Empty) :
    t ∈ A.language ↔ A.Produces A.init 0 t :=
  Iff.rfl

end ParikhTreeAutomaton

end Cslib.Automata
