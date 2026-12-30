# An additive variant of the reduction of second-order arithmetic

Let $\mathcal L$ be a many-sorted first-order language with a sort $R$ carrying a constant $1$, a function $+$ and a relation $\lt$, and let $\mathcal C$ be a class of $\mathcal L$-structures in each of which $R$ with these symbols is the group $(\mathbb R, +)$ with its usual order, the constant $1$ denoting the number $1$. Write $T$ for the theory of $\mathcal C$. Suppose that in one and the same structure of $\mathcal C$ a formula $\nu(x)$ of $\mathcal L$, whose only free variable $x$ has sort $R$, picks out exactly the natural numbers among the scalars, and a formula $\mu(x, y, z)$ of $\mathcal L$, with three free variables of sort $R$, holds exactly when $z = xy$. Then some primitive recursive function $\varphi \mapsto \varphi''$ from sentences of [second-order arithmetic](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md) to $\mathcal L$-sentences has the property that $\varphi$ is true in the standard model exactly when $\varphi'' \in T$.

## Depends on

- [Second-order arithmetic and its standard model](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

- [Defining the natural numbers over the real field reduces second-order arithmetic](definable-naturals-reduce-second-order-arithmetic.md)

## Expansion

A good expansion adds pages for:

- the sentence Mult built from $\mu$, which holds in a structure of $\mathcal C$ exactly when $\mu$ defines the multiplication of real numbers there (§3.3, pp. 27–28);
- the rewriting of first-order formulas so that products occur only in atomic formulas $xy = z$ between variables (p. 29).

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003. Version read: arXiv:0904.3482v3, §3.3, pp. 27–29 (the sentence Mult, Theorem 3 and its proof). <https://arxiv.org/abs/0904.3482v3>
