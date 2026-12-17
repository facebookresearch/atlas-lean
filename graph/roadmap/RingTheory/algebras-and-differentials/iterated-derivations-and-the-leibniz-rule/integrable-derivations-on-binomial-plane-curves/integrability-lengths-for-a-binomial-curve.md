# Hasse–Schmidt integrability lengths for a binomial plane curve

Let $k$ be a reduced commutative ring of prime characteristic $p$. For positive integers $n,q$ put $h=x^n-y^q$ and $A=k[x,y]/(h)$. Assume at least one exponent is prime to $p$; by exchanging the variables if needed, take $p\nmid q$. We also write $x,y$ for their residue classes in $A$.

For a positive integer $i$ or $i=\infty$, an $i$-integral of a $k$-derivation $\delta$ of $A$ consists of $k$-linear operators $D_j:A\to A$ for $0\le j\le i$ (all $j\ge0$ at infinite length). They have $D_0=\mathrm{id}_A$, $D_1=\delta$, and their product rule is

$$
D_j(ab)=\sum_{r=0}^jD_r(a)D_{j-r}(b)\qquad(a,b\in A).
$$

Write $\operatorname{IDer}_k(A;i)$ for the $A$-submodule of $\operatorname{Der}_k(A)$ consisting of the derivations with an $i$-integral. At $i=\infty$ one sequence must work in every degree. The generators below are derivations on $A$ induced by the displayed polynomial vector fields; angle brackets denote $A$-span, not a choice of basis.

**Tirado Hernández, Proposition 2.1.** The modules are as follows.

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

## Proof depends on

- Corollary 1.10, recalled from Narváez Macarro, lifts integrals on the quotient to logarithmic Hasse–Schmidt derivations on the polynomial ring, whose coefficient maps preserve $(h)$.
- The weighted Euler field has a logarithmic integral by the quasihomogeneous result cited in the proof, while the gradient-ideal criterion recalled in Proposition 1.12 integrates the other generator in the prime-to-$p$ case.
- Comparing coefficients of the substituted equation (pp. 5–6) forces divisibility first by $y^\gamma$ and, in the exceptional case, by one further $y$ in the part of the coefficient of $\partial_x$ left after taking out multiples of $x$; the vanishing [Nilradical of a commutative ring](../../../commutative-rings/prime-ideals-and-radicals/nilradical.md) in $k$ lets the proof infer that a coefficient vanishes from its vanishing $p$-power.
- The recursive substitution on pp. 6–8 chooses higher coefficients in the image of $y$ so that the relation $x^n=y^q$ holds to every order for the surviving $y$-multiple of $\partial_x$.

## Expansion

Determine the coefficient ideal of an integrable derivation at each length, distinguishing the obstruction at a finite length from the construction of a single infinite integral.

## Related results

- [A leap in the modules of integrable derivations](https://github.com/facebookresearch/atlas-lean/blob/b22c147934a564b9d7f5bd497ceb4980fea9ce2e/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/hasse-schmidt-integrability-and-leaps/leaps.md) defines a leap by a strict drop in the submodule of possible first components.
- [Closure under Lie brackets at a fixed Hasse–Schmidt length](https://github.com/facebookresearch/atlas-lean/blob/a809c7f44111430931519e56a607230525e7de9b/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/brackets-of-integrable-derivations/bracket-closure-at-fixed-length.md) concerns a structural property of each submodule rather than its generators for a particular curve.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71. DOI: `10.4171/RSMUP/49`. Locators for [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1): scope on p. 1; Definitions 1.1 and 1.3 and Remark 1.4 on p. 2; Corollary 1.10 and Proposition 1.12 on p. 3; Proposition 2.1 on p. 4 and its proof on pp. 4–8.
