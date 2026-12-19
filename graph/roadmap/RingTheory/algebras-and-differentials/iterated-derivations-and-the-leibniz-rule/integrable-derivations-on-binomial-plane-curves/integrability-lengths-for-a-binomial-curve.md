# Hasse–Schmidt integrability lengths for a binomial plane curve

Let $k$ be a reduced commutative ring of prime characteristic $p$. For positive integers $n,q$ put $h=x^n-y^q$ and $A=k[x,y]/(h)$. Assume at least one exponent is prime to $p$; by exchanging the variables if needed, take $p\nmid q$. We also write $x,y$ for their residue classes in $A$.

For a positive integer $i$ or $i=\infty$, an $i$-integral of a $k$-derivation $\delta$ of $A$ consists of $k$-linear operators $D_j:A\to A$ for $0\le j\le i$ (all $j\ge0$ at infinite length). They have $D_0=\mathrm{id}_A$, $D_1=\delta$, and their product rule is

$$
D_j(ab)=\sum_{r=0}^jD_r(a)D_{j-r}(b)\qquad(a,b\in A).
$$

Write $\operatorname{IDer}_k(A;i)$ for the $A$-submodule of $\operatorname{Der}_k(A)$ consisting of the derivations with an $i$-integral. At $i=\infty$ one sequence must work in every degree. The generators below are derivations on $A$ induced by the displayed polynomial vector fields; angle brackets denote $A$-span, not a choice of basis.

The modules are as follows.

1. If $p\nmid n$ and $p\nmid q$, then $\operatorname{IDer}_k(A;\infty)=\operatorname{Der}_k(A)$, generated over $A$ by the two fields

    $$
    qx\partial_x+ny\partial_y,\qquad qy^{q-1}\partial_x+nx^{n-1}\partial_y.
    $$

2. If $p\mid n$ and $q=1$, then $\operatorname{IDer}_k(A;\infty)=\operatorname{Der}_k(A)=A\partial_x$.

3. If $p\mid n$, $p\nmid q$ and $q\ge2$, write $n=sp^\alpha$ with $p\nmid s$ and put $\gamma=\lceil(q-1)/p^\alpha\rceil$. For $1\le i<p^\alpha$ the module is $A\partial_x$. For $i\ge p^\alpha$, including $i=\infty$, it is

    $$
    \langle x\partial_x,\ y^\gamma\partial_x\rangle
    $$

    unless **both** $s=1$ and $p^\alpha\mid(q-1)$. In that exceptional case let $\beta=v_p(q-1)$, the largest integer $b$ for which $p^b\mid(q-1)$. The module is still $\langle x\partial_x,y^\gamma\partial_x\rangle$ for $p^\alpha\le i<p^{\alpha+\beta}$, but for $p^{\alpha+\beta}\le i\le\infty$ it is

    $$
    \langle x\partial_x,\ y^{\gamma+1}\partial_x\rangle.
    $$

## Depends on

- In the [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md), the [Ideal of a ring](../../../commutative-rings/ideal.md) used here is the principal ideal $(h)$: a vector field on $k[x,y]$ induces one on $A$ when it preserves this ideal.
- Each $D_j$ is a [Linear map](../../../../Algebra/modules/linear-map.md) over $k$; it is the coefficient identity, not repeated composition of $D_1$, that defines the higher operators.
- $k$ is reduced when its [Nilradical of a commutative ring](../../../commutative-rings/prime-ideals-and-radicals/nilradical.md) is zero.
- Each $\operatorname{IDer}_k(A;i)$ is a [Submodule](../../../../Algebra/modules/submodule.md) of the $A$-module $\operatorname{Der}_k(A)$, and every answer is given as an $A$-span.

## Proof depends on

- [Nilradical of a commutative ring](../../../commutative-rings/prime-ideals-and-radicals/nilradical.md)

## Expansion

Determine the coefficient ideal of an integrable derivation at each length, distinguishing the obstruction at a finite length from the construction of a single infinite integral.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71. DOI: `10.4171/RSMUP/49`. Locators for [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1): Definitions 1.1 and 1.3 and Remark 1.4 on p. 2, for the definitions of an $i$-integral and of $\operatorname{IDer}_k(A;i)$.

The main result is derived here.
