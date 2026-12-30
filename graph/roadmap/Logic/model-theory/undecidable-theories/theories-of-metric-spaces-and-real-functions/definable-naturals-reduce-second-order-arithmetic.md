# Defining the natural numbers over the real field reduces second-order arithmetic

Let $\mathcal L$ be a many-sorted first-order language with a sort $R$ carrying constants $0$, $1$ and functions $+$, $\times$, and let $\mathcal C$ be a class of $\mathcal L$-structures in each of which $R$ with these symbols is the field of real numbers. Write $T$ for the theory of $\mathcal C$, the set of $\mathcal L$-sentences true in every member of $\mathcal C$. Suppose that some formula $\nu(x)$ of $\mathcal L$, whose only free variable $x$ has sort $R$, picks out exactly the natural numbers among the scalars of at least one structure of $\mathcal C$. Then some primitive recursive function $\varphi \mapsto \varphi'$ from sentences of [second-order arithmetic](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md) to $\mathcal L$-sentences has the property that $\varphi$ is true in the standard model exactly when $\varphi' \in T$.

## Remarks

The source's claims beyond the statement above. The conclusion survives when $\nu$ may carry further free variables as parameters, provided that $\nu$ picks out the natural numbers for one choice of values of the parameters in one structure of $\mathcal C$ (§3.3, p. 29; stated without proof).

## Depends on

- [Second-order arithmetic and its standard model](../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

- [A sentence saying that a formula defines the natural numbers among the reals](sentence-saying-a-formula-defines-the-naturals-among-the-reals.md)
- [Translating second-order arithmetic into a language for the real numbers](translating-second-order-arithmetic-into-a-language-of-the-reals.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.2, Theorem 2 and its proof, p. 27. <https://arxiv.org/abs/0904.3482v3>
