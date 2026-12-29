# Defining the natural numbers over the real field reduces second-order arithmetic

Let $\mathcal L$ be a many-sorted first-order language with a sort $R$ carrying constants $0$, $1$ and functions $+$, $\times$, and let $\mathcal C$ be a class of $\mathcal L$-structures in each of which $R$ with these symbols is the field of real numbers. Let $T$ be the theory of $\mathcal C$, the set of $\mathcal L$-sentences true in every member of $\mathcal C$. Suppose that some formula $\nu(x)$ of $\mathcal L$, whose only free variable $x$ has sort $R$, picks out exactly the natural numbers among the scalars of at least one structure of $\mathcal C$. Then some primitive recursive function $\varphi \mapsto \varphi'$ from sentences of [second-order arithmetic](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md) to $\mathcal L$-sentences has the property that $\varphi$ is true in the standard model exactly when $\varphi' \in T$.

## Depends on

- [Second-order arithmetic and its standard model](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

- [Computable relations are definable in the standard model of arithmetic](../../../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/computable-relations-are-definable-in-the-standard-model.md)

## Expansion

A good expansion adds pages for:

- the sentence Peano built from $\nu$, which holds in a structure whose scalars form the real field exactly when $\nu$ defines $\mathbb N$ there (§3.1, p. 23);
- the injective coding of sets of natural numbers by real numbers through ternary expansions, with a formula that defines its digit relation from $\nu$ and a formula that picks one code for each set (§3.2, pp. 24–26);
- the translation of sentences of second-order arithmetic into $\mathcal L$ and its correctness in every structure of $\mathcal C$ satisfying Peano (pp. 26–27).

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003. Version read: arXiv:0904.3482v3, §3.1, p. 23 (the sentence Peano), §3.2, pp. 24–27 (the coding of sets of natural numbers, Theorem 2 and its proof). <https://arxiv.org/abs/0904.3482v3>
