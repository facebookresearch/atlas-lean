# Groups of order 4q for an odd prime q > 3

Let $q > 3$ be a prime, let $C_n$ denote a cyclic group of order $n$, and let $x$ generate $C_q$. Consider the following groups of order $4q$:

1. the abelian groups $C_q \times C_4$ and $C_q \times (C_2 \times C_2)$;
2. the semidirect product $C_q \rtimes_{\varphi_1} C_4$, where a generator of $C_4$ acts on $C_q$ by inversion $x \mapsto x^{-1}$;
3. the semidirect product $C_q \rtimes_{\varphi_2} (C_2 \times C_2)$, where each of the two generators $(1, 0)$ and $(0, 1)$ of $C_2 \times C_2$ acts on $C_q$ by inversion, so that $(1, 1)$ acts trivially;
4. when $q \equiv 1 \pmod 4$, the semidirect product $C_q \rtimes_{\varphi_3} C_4$, where a generator of $C_4$ acts on $C_q$ by $x \mapsto x^z$ for an integer $z$ with $z^2 \equiv -1 \pmod q$.

Then:

- if $q \equiv 3 \pmod 4$, there are exactly four groups of order $4q$ up to isomorphism, two abelian and two nonabelian, namely the groups in items 1–3;
- if $q \equiv 1 \pmod 4$, there are exactly five groups of order $4q$ up to isomorphism, two abelian and three nonabelian, namely the groups in items 1–4.

Every group of order $4q$ is isomorphic to one of the groups listed for its case, and the groups listed for each case are pairwise nonisomorphic.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for $q$
- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md), for $C_n$
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for the direct products
- [Semidirect product of groups](../semidirect-product.md), for the semidirect products
- [Automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for the actions on $C_q$
- [Abelian group](../../../group-basics/abelian-group.md), for the abelian and nonabelian groups
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism

## Proof depends on

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for the number $n_q$ of Sylow $q$-subgroups
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid 4$
- [A unique Sylow p-subgroup is normal](../../../sylow-and-hall-subgroups/sylow-theorems/a-unique-sylow-subgroup-is-normal.md), for the normal Sylow $q$-subgroup $N$
- [A group with a normal subgroup and a complement is a semidirect product](../a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for $G \cong N \rtimes K$ with $K$ a Sylow $2$-subgroup
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for $\operatorname{Aut}(C_q) \cong (\mathbb{Z}/q\mathbb{Z})^\times$
- [Compatible isomorphisms of the factors give an isomorphism of semidirect products](../compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md), to identify semidirect products whose actions differ by an automorphism of the acting group
- [Invariant factor decomposition of finite abelian groups](../../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), for the groups of order $4$
- [A group of order p² is abelian for a prime p](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-group-of-order-p-squared-is-abelian.md), applied to the subgroup of order $4$
- [A finite subgroup of the units of an integral domain is cyclic](../../../group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the units modulo $q$

## Sources

- H. Dietrich, B. Eick and X. Pan, [*Groups whose orders factorise into at most four primes*](https://arxiv.org/pdf/2012.02933v3), J. Symbolic Comput. 108 (2022), 23–40; in the authors’ corrected arXiv copy, §2.1, Theorem 2.1(a), p. 2; §2.2, Theorem 2.2, Notation 2.3 and Table 1, p. 3; §3.4, p. 10 (specialize $p=2$, $q>3$).
- K. Conrad, *Semidirect products*, Theorem 7.1, p. 12, and proof, pp. 13–14, (7.2)–(7.4) and concluding paragraph.
- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01, Lemma 3.18, p. 49 (changing coordinates in the acting group). In item 3, Table 1 of Dietrich–Eick–Pan uses one inverting and one trivial generator; the page uses a different basis of the same complement.
