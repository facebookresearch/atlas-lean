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

## Proof sketch

Given functions that code a pair of infinite words and a run, that the run accepts the pair is arithmetical: the steps are legal and consecutive from the initial state, the concatenated labels agree with both words and have unbounded length on each tape, and the visits to accepting states are unbounded.

1. Universality: for every pair there is an accepting run. One function codes the two words, so this is a $\Pi^1_2$ formula.
2. Cofiniteness: the complement is finite exactly when every sequence of pairwise distinct pairs has a member in $R_z$. One function codes the sequence. Pairwise distinctness is arithmetical: for each two distinct indices, the pairs differ in some letter on at least one tape. The existential function codes a run, and a number quantifier chooses the member of the sequence.
3. Inclusion: for every pair and every function $r$, there is a function $s$ such that if $r$ codes an accepting run of $y$ on the pair, $s$ codes an accepting run of $z$ on it. The universal function variables combine into one.
4. Equivalence: inclusion in both directions. A conjunction of two $\Pi^1_2$ formulas is $\Pi^1_2$: pair the universal function variables and, separately, the existential ones.

## Expansion

Isolate the arithmetical test of the sketch, that a coded computation accepts a given pair of infinite words, on a page of its own.

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364. Journal numbering: Definition 2.4 (p. 342), Definition 4.1 (p. 358), Theorem 4.6 and the membership part of its proof (p. 359); for the corresponding one-counter arguments, proofs of Theorems 3.9 (runs), 3.13 (sequences) and 3.15 (inclusion in both directions) (pp. 349–350).

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
