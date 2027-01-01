/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.WeakMemory.RC11

/-!
# RC11 without mixed SC accesses gives the C11 guarantee

`Cslib.Semantics.WeakMemory.RC11.Execution.scEvents_hb_scEvents_le_transGen_psc` states that, for
every finite RC11 execution in which SC accesses are to distinguished locations (whenever two
events other than the initial writes access the same location and the first has mode `sc`, so
does the second), every happens-before edge between two SC events lies in the transitive closure
of the partial SC relation.
-/

@[expose] public section

namespace Cslib.Semantics.WeakMemory.RC11.Execution

open Relation

local infixr:75 " ;; " => Relation.Comp

variable {L V : Type*} [Finite L] [Finite V] {zero : V} {n : ℕ}

/-- **RC11 without mixed SC accesses gives the C11 guarantee.** Let $G$ be a finite RC11
execution in which SC accesses are to distinguished locations: for all events $a, b$ of $G$ other
than the initialization writes, if $a$ has mode $sc$ and accesses the same location as $b$, then
$b$ has mode $sc$. Then $[E^{sc}] ; \mathtt{hb} ; [E^{sc}] \subseteq \mathtt{psc}^+$: whenever $a$
and $b$ are events of mode $sc$ and $a$ happens before $b$, the pair $(a, b)$ lies in the
transitive closure of the partial SC relation $\mathtt{psc}$.

The execution is not assumed to be consistent. Here $E^{sc}$ is the set of events of mode $sc$
(accesses and fences, `scEvents`), and two events access the same location as in
`Label.SameLoc`, so fences access no location.

Source: O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, *Repairing sequential
consistency in C/C++11*, PLDI 2017, §3.4, Proposition 3 (not read; unverified). -/
public theorem_wanted scEvents_hb_scEvents_le_transGen_psc (G : Execution L V zero n)
    (hdist : ∀ a b, (∀ x, G.init x ≠ a) → (∀ x, G.init x ≠ b) → (G.lab a).mode = .sc →
      (G.lab a).SameLoc (G.lab b) → (G.lab b).mode = .sc) :
    ∀ a b, (G.scEvents ;; G.hb ;; G.scEvents) a b → TransGen G.psc a b

end Cslib.Semantics.WeakMemory.RC11.Execution
