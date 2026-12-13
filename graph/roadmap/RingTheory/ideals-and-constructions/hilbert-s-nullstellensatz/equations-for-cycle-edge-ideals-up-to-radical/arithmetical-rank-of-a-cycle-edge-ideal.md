# Arithmetical rank of a cycle edge ideal

Let $K$ be any field, let $n\ge 3$, and put $R=K[x_1,\ldots,x_n]$. The cycle $C_n$ has vertices $1,\ldots,n$, with an edge from each vertex to the next and from $n$ back to $1$, and no other edges. Its **edge ideal** is $I=(x_1x_2,x_2x_3,\ldots,x_{n-1}x_n,x_nx_1)\subset R$.

The **arithmetical rank** $\operatorname{ara}(I)$ is the least $s$ for which some $f_1,\ldots,f_s\in R$ satisfy $\sqrt{(f_1,\ldots,f_s)}=\sqrt I$. The polynomials need only generate $I$ up to radical.

Barile, Kiani, Mohammadi and Yassemi prove that $\operatorname{ara}(I)=\operatorname{pd}_R(R/I)$. The common value is:

- $2n/3$ if $n\equiv 0\pmod 3$;
- $(2n+1)/3$ if $n\equiv 1\pmod 3$;
- $(2n-1)/3$ if $n\equiv 2\pmod 3$.

Here the projective dimension is that of the quotient $R/I$ as an $R$-module, not of $I$ as a module.

## Depends on

- A [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) has undirected edges without loops; for $C_n$ each edge supplies the product of its two vertex variables.
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md) specifies the equality used to count equations in $R$, without extending the field or taking rational points.
- The [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md) is an $R$-module via the quotient map. Here [Projective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md) is applied to this module: it is the length of a minimal graded free resolution of $R/I$.

## Proof depends on

- Theorem B recalls Jacques’s computation of the projective dimension for a cycle, giving the three values above from the graded Betti numbers of $R/I$.
- For the lower bound, the authors recall that the cohomological dimension of this squarefree monomial ideal equals $\operatorname{pd}_R(R/I)$ by Lyubeznik’s result and is at most $\operatorname{ara}(I)$ by the bound cited from Hartshorne.
- When $n=3m$, Proposition 2.2 uses the Schmitt–Vogel criterion to group edge monomials into $2m$ equations without changing their radical.
- When $n=3m+1$, Proposition 2.3 gives $2m+1$ equations by leaving one more edge monomial as a separate generator.
- When $n=3m+2$, Proposition 2.4 gives $2m+1$ equations and verifies radical membership for all edge monomials, including the edge that closes the cycle.

## Expansion

The missing proof ingredients are the cycle resolution calculation for the lower bound and the three constructions of equations attaining it. This page records the statement, not a Lean proof.

## Related results

- [An odd-cycle test for an embedded associated prime](https://github.com/facebookresearch/atlas-lean/blob/eb9686201990662c4882afc2c7cd1a1134f8265b/graph/roadmap/RingTheory/noetherian-and-artinian-rings/primary-decomposition/odd-cycles-and-embedded-primes/odd-cycle-test-for-an-embedded-prime.md) (Lam–Trung, #48968) concerns embedded primes of powers of edge ideals, rather than equations defining a cycle edge ideal up to radical.

## Sources

- Margherita Barile, Dariush Kiani, Fatemeh Mohammadi and Siamak Yassemi, [*Arithmetical rank of the cyclic and bicyclic graphs*](https://doi.org/10.1142/S0219498811005634), *Journal of Algebra and Its Applications* **11** (2012), no. 2, article 1250039; Zbl 1242.13004. Locators for [arXiv:0805.1657v2](https://arxiv.org/abs/0805.1657v2): edge ideals, arithmetical rank and the quotient convention, p. 1; Theorem B (Jacques), p. 2; cycle notation and the lower bound, p. 3; Propositions 2.2–2.4, pp. 3–5; Theorem 2.5, p. 6.
