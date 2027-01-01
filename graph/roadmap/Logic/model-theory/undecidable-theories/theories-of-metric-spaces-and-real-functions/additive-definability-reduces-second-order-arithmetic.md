# An additive variant of the reduction of second-order arithmetic

Let $\mathcal L$ be a many-sorted first-order language with a sort $R$ carrying a constant $1$, a function $+$ and a relation $\lt$, and let $\mathcal C$ be a class of $\mathcal L$-structures in each of which $R$ with these symbols is the group $(\mathbb R, +)$ with its usual order, the constant $1$ denoting the number $1$. Write $T$ for the theory of $\mathcal C$. Suppose that in one and the same structure of $\mathcal C$ a formula $\nu(x)$ of $\mathcal L$, whose only free variable $x$ has sort $R$, picks out exactly the natural numbers among the scalars, and a formula $\mu(x, y, z)$ of $\mathcal L$, with three free variables of sort $R$, holds exactly when $z = xy$. Then some primitive recursive function $\varphi \mapsto \varphi''$ from sentences of [second-order arithmetic](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md) to $\mathcal L$-sentences has the property that $\varphi$ is true in the standard model exactly when $\varphi'' \in T$.

## Remarks

The source's claims beyond the statement above. The conclusion survives when $\nu$ and $\mu$ may carry further free variables as parameters, provided that, in one structure of $\mathcal C$ and for one choice of values of the parameters, $\nu$ picks out the natural numbers and $\mu$ holds exactly when $z = xy$; [the reduction over the real field](definable-naturals-reduce-second-order-arithmetic.md) allows parameters in $\nu$ in the same way (p. 29; stated without proof).

## Depends on

- [Second-order arithmetic and its standard model](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

- [Defining the natural numbers over the real field reduces second-order arithmetic](definable-naturals-reduce-second-order-arithmetic.md)
- [A sentence saying that a formula defines the multiplication of real numbers](sentence-saying-a-formula-defines-real-multiplication.md)
- [Multiplication can be unnested in first-order formulas](unnesting-multiplication-in-first-order-formulas.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.3, Theorem 3 and its proof, pp. 28–29. <https://arxiv.org/abs/0904.3482v3>
