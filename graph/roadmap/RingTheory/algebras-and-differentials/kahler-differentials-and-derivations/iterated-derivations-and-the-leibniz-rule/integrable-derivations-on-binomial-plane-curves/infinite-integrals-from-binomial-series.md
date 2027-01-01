# Infinite integrals on a binomial plane curve from binomial series

Let $k$ be a commutative ring of prime characteristic $p$. Let $n=sp^\alpha$ with $\alpha\ge1$ and $p\nmid s$, let $q\ge2$ with $p\nmid q$, and let $A=k[x,y]/(x^n-y^q)$. Then the following derivations of $A$ have infinite integrals:

1. $x\,\partial_x$;
2. $y^c\,\partial_x$ for every integer $c\ge0$ with $c\,p^\alpha\ge q$;
3. $y^c\,\partial_x$ for every integer $c\ge0$ with $c\,p^\alpha\ge q-1$, if $s\ge2$.

In items 2 and 3 there is an infinite integral with $X=x+y^cT$.

## Depends on

- [Extending a fixed sequence and integrating a derivation](../hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md)
- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md)

## Proof depends on

- [Integrals on a binomial plane curve as solutions of the curve equation](integrals-as-solutions-of-the-curve-equation.md)
- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md), item 1
- [Logarithmic subgroups and integrable first-component submodules](../hasse-schmidt-integrability-and-leaps/integrable-submodules.md)
- [The $p$th power of a sum of commuting elements in characteristic $p$](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/prime-power-of-a-sum-of-commuting-elements.md), used $\alpha$ or more times
- The formal binomial series $(1+t)^r$ over $\mathbb Q$ multiply by adding the exponents (`PowerSeries.binomialSeries_add` in Mathlib). For $r=\frac sq$ this series is the only solution $U$ of $U^q=(1+t)^s$ with $U(0)=1$, and solving this equation for one coefficient after the other over $\mathbb Z[\frac1q]$ shows that its coefficients lie in this ring. As $q$ is invertible in $k$, the solution over $\mathbb Z[\frac1q]$ has an image over $k$

## Expansion

Compare the integrals with those in the proof of the classification cited below.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71, [doi:10.4171/RSMUP/49](https://doi.org/10.4171/RSMUP/49); in [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1), Proposition 2.1, p. 4: background, for the classification of integrable derivations.
- The statement in this form and its proof are derived here.
