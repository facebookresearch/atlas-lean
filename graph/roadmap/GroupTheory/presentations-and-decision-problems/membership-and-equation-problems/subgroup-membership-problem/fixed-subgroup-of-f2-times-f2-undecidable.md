# Undecidable membership in a fixed finitely generated subgroup of F₂ × F₂

Let $F_2$ be the free group on $x,y$. There is a fixed finitely generated subgroup $H\le F_2\times F_2$ for which no algorithm decides membership. The input is a single word in $(x,1),(y,1),(1,x),(1,y)$ and their inverses, not a generating list for $H$.

More precisely, one can choose a finite presentation on $k\ge 2$ generators of a group $Q$ with unsolvable word problem. Write $\pi:F_k\to Q$ for the quotient map from the free group on these generators. For a suitable injective homomorphism $\iota:F_k\to F_2$, the subgroup is

$$
H=\{(\iota(u),\iota(v)):u,v\in F_k,\ \pi(u)=\pi(v)\}.
$$

For every word $w$ in the generators of the presentation and their inverses, the reduction is

$$
\pi(w)=1\quad\Longleftrightarrow\quad (\iota(w),1)\in H.
$$

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Signed words](../../word-problem-for-groups/word.md)
- [Solvable word problem](../../word-problem-for-groups/word-problem-solvable.md)
- [Membership problem for a subset of a finitely generated group](../submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../word-problem-for-groups/novikov-unsolvable.md)
- [Tietze equivalence of finite presentations](../../../free-groups/subgroups-of-free-groups/schreier-bases-and-subgroup-presentations/tietze-equivalence-of-finite-presentations.md), for adjoining generators defined to be the identity if needed
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Generators of the Mihailova fiber product](mihailova-fiber-product-generators.md)
- [Membership in a fixed Mihailova subgroup and the word problem in its quotient](../../conjugacy-order-and-power-problems/conjugacy-problem-in-group-extensions/fixed-mihailova-subgroup-membership.md)
- [Free subgroups of every finite rank in F₂ and membership in their squares](free-subgroups-in-f2-and-membership.md)

## Sources

- Emmanuel Breuillard and Georgi Kocharyan, [*Undecidability of the stabilizer and zero-in-the-corner problems for matrix groups*](https://arxiv.org/pdf/2403.14875v1), International Journal of Algebra and Computation 35 (2025), 939–951; arXiv:2403.14875v1, §2, p. 3, definition of the Mihailova construction and proof of Theorem 4, for the embedded subgroup and the test using $(w,1)$.
- O. Bogopolski and E. Ventura, [*A recursive presentation for Mihailova's subgroup*](https://arxiv.org/pdf/0810.0690v1), Groups, Geometry, and Dynamics 4 (2010), 407–417; arXiv:0810.0690v1, §1, p. 1, for the fixed-subgroup problem and its equivalence to the word problem, and §4, p. 8, proof of Theorem 4.2, for undecidability in the rank-two square.
