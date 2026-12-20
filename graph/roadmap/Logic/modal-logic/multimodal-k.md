# Kripke semantics of multimodal $K_m$

Let $P$ be a set of proposition letters and $I$ a set of modality indices, with
$m=|I|$. Neither set has to be finite or nonempty. For the translation from
ALC we use the following term grammar, with $p\in P$ and $i\in I$:

$$
\varphi ::= p \mid \top \mid \bot \mid \neg\varphi
 \mid (\varphi\wedge\varphi) \mid (\varphi\vee\varphi)
 \mid \langle i\rangle\varphi \mid [i]\varphi .
$$

These are finite trees with a separate constructor for each alternative. This
is a convention for raw terms, not the grammar of the
[indexed unary modal language](undecidable-modal-logics/formula-3.md).
To interpret a tree in that language, expand $\top$ as $\neg\bot$, $\varphi\wedge\psi$ as
$\neg(\neg\varphi\vee\neg\psi)$ and $[i]\varphi$ as
$\neg\langle i\rangle\neg\varphi$. Write $\varphi\to\psi$ for
$\neg\varphi\vee\psi$.

Take any [indexed relational model](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)
$M=(W,(R_i)_{i\in I},V)$: $W$ is a nonempty set of worlds, each $R_i$ is an
arbitrary subset of $W\times W$, and $V(p)\subseteq W$ is the set of worlds
where $p$ is true. There are no conditions relating the different $R_i$.

At $w\in W$, write $M,w\models\varphi$ for truth of $\varphi$. An atom $p$
holds exactly when $w\in V(p)$; $\top$ always holds and $\bot$ never holds.
Negation, conjunction and disjunction mean respectively that the argument
fails, both arguments hold, or at least one holds, all at $w$. The modal clauses are

$$
\begin{aligned}
M,w\models\langle i\rangle\varphi
 &\iff \exists v\in W\; ((w,v)\in R_i \land M,v\models\varphi),\\
M,w\models[i]\varphi
 &\iff \forall v\in W\; ((w,v)\in R_i \implies M,v\models\varphi).
\end{aligned}
$$

With no $R_i$-successors the diamond is false and the box is true.
Fix $P$ and $I$, but let $W$ range over **all nonempty sets**. A formula is
*satisfiable* if it holds at some world of some model on some such $W$.
Multimodal $K_m$ consists of the *valid* formulas: for every such $W$, every
model on $W$ and every $w\in W$, the formula holds at $w$.

## Expansion

The separate raw constructors and the outer quantifiers over world sets
are conventions of this page. A decomposition should distinguish raw terms
from their expansions, relate their truth conditions at a world, and express
satisfiability and validity by quantifying over nonempty carriers as well as
models on each carrier.

## Depends on

- [Indexed unary modal formulas](undecidable-modal-logics/formula-3.md)
- [Relational models with indexed accessibility relations](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)

## Proof depends on

None.

## Sources

- ATLAS, `ModalProducts.Formula` and `Cslib.Modal.StepwiseRemoval.RelModel`
  (linked above). The term grammar here keeps the unexpanded operations for
  the ALC translation; the indexed formula type does not take truth,
  conjunction or box as primitive constructors.
- F. Montesi, CSLib, *Modal Logic*,
  [formula constructors](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L49-L60),
  [Boolean operations](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L86-L106)
  and [dual modality](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L167-L170).
- F. Montesi and M. Girlando, CSLib, *Semantics of Modal Logic*,
  [model and satisfaction](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L18-L30),
  [Boolean truth conditions](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L57-L102)
  and [validity over a class of models](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L348-L361)
  (for a fixed world set; here the nonempty world set also varies).
- F. Montesi, CSLib, *Unary Modal Logic*,
  [`Satisfies.dynDiamond_iff_exists` and `Satisfies.dynBox_iff_forall`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Unary/Basic.lean#L36-L43),
  with [`Frame.ofRelations_diagonal_iff`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/Frame/Basic.lean#L99-L112).
