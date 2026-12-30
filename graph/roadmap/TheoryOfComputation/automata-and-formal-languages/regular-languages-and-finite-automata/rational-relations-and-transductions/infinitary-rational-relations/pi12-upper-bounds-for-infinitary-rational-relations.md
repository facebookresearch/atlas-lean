# Π¹₂ upper bounds for four problems about infinitary rational relations

Let $\Omega'=\{a,b,E,A,B,F,0,C\}$ and $X=(\Omega')^\omega$. In the effective enumeration of Büchi transducers over $\Omega'$ on both tapes, write $R_z\subseteq X\times X$ for the relation accepted by the transducer with index $z\in\mathbb N$.
Use the computable pairing bijection $\langle\cdot,\cdot\rangle:\mathbb N^2\to\mathbb N$ to code pairs of indices.

**Lemma.** Each of the following sets belongs to the analytical class $\Pi^1_2$:

1. Universality: $\{z\in\mathbb N:R_z=X\times X\}$.
2. Cofiniteness: $\{z\in\mathbb N:(X\times X)\setminus R_z\text{ is finite}\}$.
3. Inclusion: $\{\langle y,z\rangle:y,z\in\mathbb N,\ R_y\subseteq R_z\}$.
4. Equivalence: $\{\langle y,z\rangle:y,z\in\mathbb N,\ R_y=R_z\}$.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [The analytical class $\Pi^1_n$](../../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)
- [The pairing function is computable](../../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Proof depends on

- [The first projection of the pairing function is computable](../../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)

## Expansion

Isolate the arithmetical test that a coded computation accepts a given pair of infinite words, including unbounded progress on both tapes.
Give the function quantifiers for each problem separately. For cofiniteness, account for sequences of pairwise distinct pairs, not just a single pair. For inclusion, distinguish a run of the first transducer from a witnessing run of the second; handle both directions for equivalence.

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364. Journal numbering: Definition 2.4 (p. 342), Definition 4.1 (p. 358), Theorem 4.6 and the membership part of its proof (p. 359); for the corresponding one-counter arguments, proofs of Theorems 3.9, 3.13 and 3.15 (pp. 349–350).

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
