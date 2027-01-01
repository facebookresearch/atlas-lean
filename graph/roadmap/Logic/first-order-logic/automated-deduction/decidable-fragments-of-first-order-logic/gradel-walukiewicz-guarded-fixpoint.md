# Grädel–Walukiewicz guarded fixed-point logic

Guarded fixed-point logic, the guarded fragment extended by least and greatest fixed points of guarded positive formulas, has a 2EXPTIME-complete satisfiability problem that becomes EXPTIME-complete for sentences of bounded width.

**Theorem (Grädel and Walukiewicz, 1999).** Guarded fixed-point logic $\mu\mathrm{GF}$ extends the guarded fragment (as defined on the base page on the guarded fragment) by the formation rule: if $\psi(R, \bar x)$ is a $\mu\mathrm{GF}$ formula, $R$ is a relation variable of arity $|\bar x|$ that occurs in $\psi$ only positively and never in guards, and the free first-order variables of $\psi$ are among $\bar x$, then $[\mathrm{lfp}\, R \bar x .\, \psi](\bar x)$ and $[\mathrm{gfp}\, R \bar x .\, \psi](\bar x)$ are $\mu\mathrm{GF}$ formulas. The *width* of a formula is the maximal number of free variables of its subformulas (Definition 6.2 of the paper). By Theorem 1.2 of the paper, the satisfiability problem of $\mu\mathrm{GF}$ sentences over arbitrary structures is decidable and $\mathrm{2EXPTIME}$-complete, and for sentences of bounded width it is $\mathrm{EXPTIME}$-complete. Every satisfiable $\mu\mathrm{GF}$ sentence of width $w$ has a model whose Gaifman graph has a tree decomposition with bags of at most $\max(1, w)$ elements, hence of width at most $\max(0, w - 1)$. Here the model and the tree may be infinite, and for some sentences they have to be: $\mu\mathrm{GF}$ does not have the finite model property.

## Expansion

$\mu\mathrm{GF}$ formulas are invariant under guarded bisimulation, so a satisfiable sentence has a tree-like model obtained by guarded unravelling. Such models are encoded as labelled trees whose nodes describe guarded sets of at most width many elements, and the sentence is translated into an alternating parity tree automaton accepting the encodings of its models, of size exponential in the width; emptiness of the automaton yields the doubly exponential bound in general and the singly exponential bound for bounded width. A bound on relational arity is not by itself the width condition of the theorem; the theorem is stated in terms of width.

A satisfiable sentence without finite models is $\exists x \exists y\, Rxy \wedge \forall x \forall y\, (Rxy \to \exists z\, Ryz) \wedge \forall x \forall y\, (Rxy \to [\mathrm{lfp}\, X x .\, \forall y\, (Ryx \to Xy)]\,(x))$. It holds in $\mathbb N$ with the successor relation. In a finite structure the first two conjuncts force an $R$-cycle, and no element of a cycle belongs to the least fixed point.

Key unstated prerequisites needed before this node is ready for formalization:

- Guarded bisimulation and guarded unravelling for fixed-point formulas
- Tree decompositions of possibly infinite structures; the finite analogue is [tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- Tree encodings of tree-like models and alternating parity tree automata
- Width of formulas (Definition 6.2) and its role in the automaton size

## Depends on

- [Guarded fragment of first-order logic](../../undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Formulas of the modal μ-calculus](../../../modal-logic/modal-calculus/mu-formula.md)

## Proof depends on

- [Guarded fragment of first-order logic](../../undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)

## Sources

- E. Grädel and I. Walukiewicz, "Guarded fixed point logic", in *Proceedings of the 14th Annual IEEE Symposium on Logic in Computer Science* (1999), 45–54, [doi:10.1109/LICS.1999.782585](https://doi.org/10.1109/LICS.1999.782585) (Theorem 1.2 and Definition 6.2).
