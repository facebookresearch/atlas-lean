# Integrals on a binomial plane curve as solutions of the curve equation

Let $k$ be a commutative ring, $n,q\ge1$ and $A=k[x,y]/(x^n-y^q)$. Let $i$ be a positive integer or $\infty$, and let $A_i=A[T]/(T^{i+1})$, with $A_\infty=A[[T]]$. Let $\delta$ be a $k$-derivation of $A$. The $i$-integrals $(D_j)_j$ of $\delta$ correspond one to one to the pairs $(X,Y)\in A_i^2$ with

$$
X^n=Y^q,\qquad X\equiv x+\delta(x)T,\quad Y\equiv y+\delta(y)T\pmod{T^2},
$$

by $X=\sum_jD_j(x)T^j$ and $Y=\sum_jD_j(y)T^j$.

So $\delta$ is $i$-integrable if and only if the equation $X^n=Y^q$ has a solution in $A_i$ that starts with $x+\delta(x)T$ and $y+\delta(y)T$.

## Depends on

- [Extending a fixed sequence and integrating a derivation](../hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md)
- [Series maps and the group law for higher derivations](../hasse-schmidt-integrability-and-leaps/composition.md)

## Proof depends on

- [Series maps and the group law for higher derivations](../hasse-schmidt-integrability-and-leaps/composition.md), for the homomorphism $a\mapsto\sum_jD_j(a)T^j$
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Expansion

Compare the statement with the definitions on the page cited below.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71, [doi:10.4171/RSMUP/49](https://doi.org/10.4171/RSMUP/49); in [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1), Definitions 1.1 and 1.3 and Remark 1.4, p. 2: background, for integrals of derivations.
- The statement for the curve and its proof are derived here.
