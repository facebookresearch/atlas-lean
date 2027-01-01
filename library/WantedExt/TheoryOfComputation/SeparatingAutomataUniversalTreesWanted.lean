/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.ParitySeparator
public import CSLibExt.Computability.Games.UniversalTree

/-!
# Separating automata and universal trees have the same size
-/

namespace Cslib.Automata

open Cslib.UniversalTreeWanted

/-- **Separating automata and universal trees have the same size.** Let $n$ and $d$ be positive
integers with $d$ even. Priorities are $1, \ldots, d$ (the letters of `Fin d`, read one-based), a
safety automaton is an `NA.Safety` with finitely many states, $(n, d)$-separation is
`IsParitySeparator`, and trees, their heights, sizes (numbers of leaves) and universality are those
of `Cslib.UniversalTreeWanted`.

1. Every $(n, d)$-separating safety automaton yields an $(n, d/2)$-universal tree of height $d/2$
   with as many leaves as the automaton has states.
2. Conversely, every $(n, d/2)$-universal tree of height $d/2$ yields an $(n, d)$-separating safety
   automaton with as many states as the tree has leaves that is deterministic: it has at most one
   initial state, and at most one successor for each state and priority.

The hypotheses $0 < n$ and $0 < d$ are the standing assumption of Czerwiński et al. (§3.3,
p. 7, and §4.1, p. 8), and the first item fails without them: for $d = 0$ every safety automaton
is vacuously $(n, 0)$-separating, while a tree of height $0$ has exactly one leaf; for $n = 0$ the
automaton without states is separating, while every tree with a height has at least one leaf.
A missing transition rejects, so the rejecting state of the sources' deterministic automata is not
counted.

Sources: the ATLAS roadmap page *Separating automata and universal trees have the same size*;
[J. Fearnley and N. Fijalkow, *Parity games*, in N. Fijalkow (ed.), *Games on Graphs: From Logic
and Automata to Algorithms* (ch. 2, §2.4 and Definition 2.1, pp. 74–75, deterministic safety
automata with a rejecting state; Definition 2.2, p. 83; Theorem 2.10, §2.6, p. 93, stated without
proof there, whose automata are those of §2.4)][fijalkow2026games] (not read; unverified); read
in arXiv:2305.10546v2, whose numbering is used; W. Czerwiński, L. Daviaud, N. Fijalkow,
M. Jurdziński, R. Lazić and P. Parys, *Universal trees grow inside separating automata:
quasi-polynomial lower bounds for parity games*, Proceedings of the Thirtieth Annual ACM-SIAM
Symposium on Discrete Algorithms (SODA 2019), pp. 2333–2349, doi:10.1137/1.9781611975482.142
(not read; unverified), read in arXiv:1807.10546v2: §3.3 (p. 7) for positive $n$ and $d$, §4.1
and Theorem 4.1 (pp. 8–9), the deterministic automaton built from a universal tree, and
Lemma 5.1 (§5, p. 12), which maps the leaves of a suitable $(n, d/2)$-universal tree injectively
to states of every nondeterministic safety separator. Czerwiński et al. do not prove the first
item with equality for nondeterministic automata: their Lemma 5.1 gives only an injection from
the leaves into the states. -/
public theorem_wanted separating_automata_universal_trees_same_size (n d : ℕ) :
    0 < n → Even d → 0 < d →
      (∀ (State : Type) [Finite State] (A : NA.Safety State (Fin d)),
        IsParitySeparator (d := d) A n →
          ∃ T : Tree, HasHeight T (d / 2) ∧ IsUniversal n (d / 2) T ∧
            T.size = Nat.card State) ∧
      ∀ T : Tree, HasHeight T (d / 2) → IsUniversal n (d / 2) T →
        ∃ (State : Type) (_ : Finite State) (A : NA.Safety State (Fin d)),
          A.toNA.toLTS.Deterministic ∧ A.toNA.start.Subsingleton ∧
            IsParitySeparator (d := d) A n ∧ Nat.card State = T.size

end Cslib.Automata
