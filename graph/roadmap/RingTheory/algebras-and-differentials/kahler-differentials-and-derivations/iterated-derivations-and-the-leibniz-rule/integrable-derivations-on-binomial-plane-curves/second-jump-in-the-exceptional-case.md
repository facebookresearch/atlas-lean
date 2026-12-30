# The second jump of integrability on a binomial plane curve

Let $k$ be a reduced commutative ring of prime characteristic $p$. Let $\alpha\ge1$ and $n=p^\alpha$, let $q\ge2$ be an integer such that $p^\alpha$ divides $q-1$, and let $A=k[x,y]/(x^n-y^q)$. Put $\gamma=\frac{q-1}{p^\alpha}$, and let $\beta=v_p(q-1)\ge\alpha$ be the exponent of $p$ in $q-1$.

1. The derivation $y^\gamma\,\partial_x$ of $A$ has a $(p^{\alpha+\beta}-1)$-integral, given by $X=x+y^\gamma T$ and $Y=y+T^{p^\alpha}$.
2. If $u\in A$ and $u\,\partial_x$ has a $p^{\alpha+\beta}$-integral, then $u\in(x,\,y^{\gamma+1})A$. In particular $y^\gamma\,\partial_x$ has no $p^{\alpha+\beta}$-integral if $k\ne0$.

## Depends on

- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md), which is zero for a reduced ring
- [Extending a fixed sequence and integrating a derivation](../hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md)
- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md)

## Proof depends on

- [Integrals on a binomial plane curve as solutions of the curve equation](integrals-as-solutions-of-the-curve-equation.md)
- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md), item 1
- [A Frobenius obstruction to integrals on a binomial plane curve](frobenius-obstruction.md), for $u\in(x,y^\gamma)A$
- [Scaling, truncating and spacing the coefficient maps](../hasse-schmidt-integrability-and-leaps/changes-of-parameter.md), to pass from a $p^{\alpha+\beta}$-integral to a $p^\alpha$-integral
- [Infinite integrals on a binomial plane curve from binomial series](infinite-integrals-from-binomial-series.md), items 1 and 2
- [Logarithmic subgroups and integrable first-component submodules](../hasse-schmidt-integrability-and-leaps/integrable-submodules.md)
- [The $p$th power of a sum of commuting elements in characteristic $p$](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/prime-power-of-a-sum-of-commuting-elements.md), used $\alpha$ or more times

## Expansion

Compare the obstruction with the exceptional case in the proof of the classification cited below. The proof embeds $A$ in $k[z]$ by $x\mapsto z^q$, $y\mapsto z^n$.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71, [doi:10.4171/RSMUP/49](https://doi.org/10.4171/RSMUP/49); in [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1), Proposition 2.1, p. 4: background, for the exceptional case.
- The statement in this form and its proof are derived here.
