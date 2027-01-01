/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Quantified

@[expose] public section

/-!
# First-order modal logics of single Kripke frames

The first-order modal logic of a Kripke frame `(W, R)` is the family of formulas valid on it, either
over all predicate frames on `(W, R)` with expanding domains (`FrameValid`) or over those with one
constant domain shared by all worlds. For closed formulas, satisfiability for a logic is
`IsSatisfiable`, and for a set `Λ` of propositional axioms, `Derivable Λ` is the least predicate
modal logic `QL` over `L = K ⊕ Λ`.

## Reference

* M. Rybakov and D. Shkatov, *Algorithmic properties of first-order modal logics of linear Kripke
  frames in restricted languages*, J. Logic Comput. 31(5) (2021), 1266–1288,
  [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), §2.
-/

namespace Cslib.Modal.Quantified

universe u v

/-- **First-order modal logics of a Kripke frame.** Let $\langle W, R\rangle$ be a Kripke frame,
with $W$ nonempty. Formulas are built from predicate letters of any arity applied to individual
variables, without constants, function symbols or equality, by $\bot$, $\wedge$, $\neg$, $\Box$
and $\forall$, the other connectives being defined; a formula with free variables among
$x_0, \dots, x_{n-1}$ is a `Formula n`. A predicate frame based on $\langle W, R\rangle$ gives each
world $w$ a nonempty domain $D(w)$ of individuals, with $D(w) \subseteq D(w')$ whenever $wRw'$,
and a model on it interprets each $n$-ary letter at $w$ as a relation on $D(w)$. $\Box\varphi$ is
true at $w$ when $\varphi$ is true at every $R$-successor of $w$ under the same assignment, and
$\forall x\, \varphi$ is true at $w$ when $\varphi$ is true at $w$ for every value of $x$ in $D(w)$.

The value is the pair $(\mathbf L(W, R), \mathbf L_c(W, R))$:

* $\mathbf L(W, R)$ contains the formulas true at every world of every model over every predicate
  frame based on $\langle W, R\rangle$, under every assignment into the local domain
  (`FrameValid`);
* $\mathbf L_c(W, R)$ contains the formulas true in the same sense over the predicate frames
  based on $\langle W, R\rangle$ with a constant domain, $D(w) = D(w')$ for all worlds $w, w'$.

Individuals are drawn from a carrier in universe `max u v`, as in `FrameValid`. In the
closed-sentence case, a formula $\varphi$ without free variables is satisfiable for a logic $L$
when $\neg\varphi \notin L$ (`IsSatisfiable`, on `Formula 0`). For a set $\Lambda$ of
propositional axioms, $\mathbf QL$ with $L = \mathbf K \oplus \Lambda$, the least predicate
modal logic containing classical predicate logic and $L$, is `Derivable Λ`.

Source: M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear
Kripke frames in restricted languages", Journal of Logic and Computation 31(5):1266–1288, 2021,
https://doi.org/10.1093/logcom/exab030; https://arxiv.org/abs/2105.11811v1, Section 2. -/
def frameLogics {World : Type u} [Nonempty World] (R : World → World → Prop) :
    ((n : ℕ) → Formula n → Prop) × ((n : ℕ) → Formula n → Prop) :=
  (fun _ p => FrameValid.{u, v} R p,
    fun _ p => ∀ (Individual : Type (max u v)) (F : PredicateFrame World Individual),
      F.rel = R → (∀ w w', F.domain w = F.domain w') → F.Valid p)

end Cslib.Modal.Quantified
