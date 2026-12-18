# A nilpotent group with decidable submonoid membership but undecidable rational subset membership

There are integers $m, n \ge 0$ such that the group $N_{2,m} \times \mathbb{Z}^n$, with $N_{2,m}$ the free nilpotent group of class 2 on $m$ generators, has decidable submonoid membership problem and undecidable rational subset membership problem.

For $m \ge 0$ let $N_{2,m}$ be the free nilpotent group of class 2 (the free 2-step nilpotent group) of rank $m$, the quotient of the free group on $m$ generators by the third term of its lower central series. There exist $m, n \ge 0$ such that the finitely generated nilpotent group $N_{2,m} \times \mathbb{Z}^n$ has decidable submonoid membership problem and undecidable rational subset membership problem (Corollary 2.8 of the source).

So for finitely generated nilpotent groups the two problems are not equivalent.

## Depends on

- [Submonoid membership problem](submonoid-membership-problem.md)
- [Rational subset membership problem](rational-subset-membership-problem.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Knapsack is undecidable for direct powers of the Heisenberg group](../knapsack-and-exponential-equations/knapsack-undecidable-direct-powers-heisenberg.md)
- [Effective intersection of a rational subset with a finite-index coset](../subgroup-and-coset-intersection-problems/rational-subset-coset-intersection.md)

## Expansion

Choose $G=N_{2,m}\times\mathbb Z^n$ with undecidable rational subset membership and with $m$ minimal. Bodart cites König, Lohrey and Zetzsche for existence and Mishchenko and Treier for the bound $m\le 26$. A knapsack query tests membership in $\{g_1\}^*\cdots\{g_k\}^*$, where $\{g_i\}^*=\{g_i^a:a\in\mathbb Z,\ a\ge0\}$, so it is a rational subset query. The passage from the linked knapsack undecidability theorem for direct powers of the Heisenberg group to an example of the required form remains unexpanded in Bodart’s proof.

The dimension reduction in Theorem 2.6 remains a separate prerequisite. It turns a submonoid membership query into finitely many rational subset queries in a computably presented subgroup $H\le G$. It solves the queries itself when $h([H,H])=h([G,G])$, so only the smaller-Hirsch-length case remains. Lemma 2.7 is another separate prerequisite: from generators of $H$, it computes a finite-index subgroup $H'$ isomorphic to $N_{2,k}\times\mathbb Z^\ell$, with $k\le m$ and $\ell\le\binom{m}{2}-\binom{k}{2}+n$. Its construction gives $[H,H]=[H',H']$, so strictly smaller derived-subgroup Hirsch length forces $k<m$. Minimality of $m$ gives decidability for these smaller-rank groups. The bounds and the ability to compute $k$ and $\ell$ let the reduction select among finitely many algorithms, as explained in Remark 2.9.

The linked coset-intersection lemma supplies the restriction of a rational subset of $H$ to the right coset $H'g$ containing the query element $g$, given the finite coset graph. By Remark 1.3, Todd–Coxeter coset enumeration computes this graph for the automaton’s label set from the finite presentation of $H$ computed in Theorem 2.6 and the generators of $H'$ computed in Lemma 2.7. After right translation by $g^{-1}$, the resulting rational subset is contained in $H'$. The remaining finite-index step uses Proposition 1.1 to convert its automaton over $H$ into one over $H'$, where the translated query can be decided.

## Sources

- C. Bodart, "Membership problems in nilpotent groups", Journal of Groups, Complexity, Cryptology 17 (2025), no. 1, article 13954, https://doi.org/10.46298/jgcc.2025.17.1.13954; arXiv:2401.15504v6 (Corollary 2.8 in Section 2, "Dimension gain for the Submonoid Membership", of arXiv:2401.15504v6, proved from Theorem 2.6 and Lemma 2.7, with Lemma 1.2 and Proposition 1.1).
