# An odd-cycle test for an embedded associated prime

Let $k$ be a field. Label the vertices of a finite simple graph $G$ by $1,\ldots,n$ and put $R=k[x_1,\ldots,x_n]$. Its edge ideal is

$$
I=(x_i x_j\mid \{i,j\}\in E(G))\subseteq R.
$$

Fix an integer $t\ge 1$ and use the ordinary ideal power $I^t$. A prime $P$ is associated to $R/I^t$ when it is the annihilator of a nonzero class in that quotient. Such a prime is **embedded** when it is not minimal among the primes containing $I^t$.

There is an embedded prime in $\operatorname{Ass}_R(R/I^t)$ if and only if some cycle in $G$ has odd length at most $2t-1$. The length counts edges; the cycle need not be induced.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) specifies the edges used for the generators. [Odd cycle lengths](../../../../GraphTheory/paths-cycles-connectivity/cycle-lengths-and-circumference/odd-cycle-lengths.md) uses the [Length of a cycle](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/length.md), not the number of distinct lengths in the graph.
- Over the [Field](../../../../Algebra/rings-and-fields/field.md) $k$, take the polynomial ring with one indeterminate for each vertex (`MvPolynomial` indexed by the vertex set); iterating the [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../hilbert-basis-theorem.md) shows that $R$ is Noetherian.
- The edge monomials generate an [Ideal of a ring](../../../commutative-rings/ideal.md). Iterating the product in [Sum, intersection and product of two ideals](../../../commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md) gives $I^t$.
- In the [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md), the annihilator of $f+I^t$ is [The colon of an ideal by an element](../colon-by-an-element.md), here $(I^t:f)$. [Testing an associated prime by embedding a cyclic quotient](../../associated-primes-of-modules/cyclic-submodule-test.md) expresses association in terms of such an element. For minimality, compare $P$ by inclusion with every prime above $I^t$, using [Prime ideal of a commutative ring](../../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md).

## Proof depends on

- Theorem 4.4 (v4, pp. 18–19) uses covers in the sense of [Vertex Cover Finsets](../../../../GraphTheory/independence-and-domination/vertex-covers/vertex-cover-finsets.md): its nonminimal case forces an odd cycle of length at most $2t-1$, and conversely a shortest odd cycle of length $2s+1\le 2t-1$ is induced and has $\mu^*=s<t$ (v4, Definition 3.3 and Example 3.4, p. 15), providing the witness for Corollary 4.5.

## Sources

- Ha Minh Lam and Ngo Viet Trung, [*Associated primes of powers of edge ideals and ear decompositions of graphs*](https://doi.org/10.1090/tran/7662), *Transactions of the American Mathematical Society* **372** (2019), no. 5, 3211–3236; Zbl 1420.13023. Locators for [arXiv:1506.01483v4](https://arxiv.org/abs/1506.01483v4): pp. 1–2 for edge ideals and embedded associated primes, p. 4 for the graph convention, pp. 18–19 for Theorem 4.4, and p. 19 for Corollary 4.5 and its proof. Lam and Trung credit this criterion to Rinaldo, Terai and Yoshida, Lemma 3.10 of their reference [29].
- Related: [Associated primes persist for powers of a graph edge ideal](https://github.com/facebookresearch/atlas-lean/blob/ccae7ddbca15e2b4b9793cba6e0161e5637f650f/graph/roadmap/RingTheory/noetherian-and-artinian-rings/associated-primes-of-modules/persistence-of-associated-primes-of-graph-edge-powers.md) concerns inclusion between two successive sets of associated primes, rather than whether the set at one power has a nonminimal member.
