/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Tree.BottomUp
public import CSLibExt.Computability.Automata.Tree.TermContexts
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The pumping lemma for recognizable tree languages

Contexts are terms `C : L.Term Unit` with `holeCount C = 1`; `C.subst fun _ => u` is `C[u]`, and
the powers of a context `C'` are the iterates `C'^0 = ()` and `C'^(n + 1) = C'^n[C']`.
-/

public section

namespace WantedExt.Computability.TreePumpingLemmaWanted

open FirstOrder Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- **Pumping lemma for recognizable tree languages.** Let $K$ be a recognizable set of ground
terms over the finite ranked alphabet of function symbols of `L` (`IsRecognizable K`). Call a
ground term $t$ *pumpable in $K$* if $t = C[C'[u]]$ for a context $C$, a nontrivial context $C'$
and a ground term $u$ such that $C[C'^n[u]] \in K$ for every $n \ge 0$. Here a context is a term
`L.Term Unit` in which the variable `()` occurs exactly once (`holeCount C = 1`), it is trivial if
it is that variable alone, $C[u]$ is `C.subst fun _ => u`, and $C'^0$ is the variable and
$C'^{n+1} = C'^n[C']$. Then:

1. there is a constant $k > 0$ such that every $t \in K$ with `groundHeight t` $> k$ is pumpable
   in $K$;
2. for every bottom-up finite tree automaton $A$ with state type $S$ recognizing $K$, one can take
   $k$ to be the number of states: every $t \in K$ with `groundHeight t` $> |S|$ is pumpable in
   $K$.

Heights count $1$ at a constant (`groundHeight`).

Source: the ATLAS roadmap page *Pumping lemma for recognizable tree languages*, after
[F. Gécseg and M. Steinby, *Tree Automata*, arXiv:1509.06233v1 (Section 2.10,
Lemma 2.10.1)][gecseg2015treeArxiv], who prove it for deterministic recognizers with $k$ states and
heights counted from $0$ at the leaves, so that their hypothesis $\mathrm{hg}(t) \ge k$ is
`groundHeight t` $> k$; and H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez,
C. Löding, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications* (2008), Section 1.2,
the Pumping Lemma (not read; unverified). -/
public theorem_wanted exists_pumping_of_isRecognizable {L : Language} [Finite (Symbol L)]
    {K : Set (L.Term Empty)} (hK : BottomUpTreeAutomaton.IsRecognizable K) :
    let Pumps (t : L.Term Empty) : Prop :=
      ∃ (C C' : L.Term Unit) (u : L.Term Empty),
        holeCount C = 1 ∧ holeCount C' = 1 ∧ C' ≠ .var () ∧
          t = C.subst (fun _ => C'.subst fun _ => u) ∧
          ∀ n : ℕ, C.subst (fun _ =>
            ((fun D : L.Term Unit => D.subst fun _ => C')^[n] (.var ())).subst fun _ => u) ∈ K
    (∃ k : ℕ, 0 < k ∧ ∀ t ∈ K, k < groundHeight t → Pumps t) ∧
      ∀ (S : Type) [Finite S] (A : BottomUpTreeAutomaton L S), A.language = K →
        ∀ t ∈ K, Nat.card S < groundHeight t → Pumps t

end WantedExt.Computability.TreePumpingLemmaWanted
