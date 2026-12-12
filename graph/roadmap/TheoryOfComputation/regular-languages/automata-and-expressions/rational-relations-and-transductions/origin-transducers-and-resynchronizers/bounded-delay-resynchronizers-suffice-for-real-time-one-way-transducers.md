# Bounded-delay resynchronizers suffice for real-time one-way transducers

Let $T_1,T_2$ be real-time one-way transducers. A synchronized word interleaves an input word with the output blocks produced while its letters are read. For two synchronized words with the same input and output projections, their *lag* is the maximum, over the prefixes through corresponding input positions, of the length of the reduced free-group difference between their output prefixes. For $d\in\mathbb N$, the $d$-delay resynchronizer $D_d$ relates the pairs whose lag is at most $d$; $D_d$ is a rational resynchronizer.

If a rational resynchronizer $R$ satisfies $T_1\subseteq_o R(T_2)$, then one can compute $d\in\mathbb N$ such that $T_1\subseteq_o D_d(T_2)$.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Rational relations and transducers](../rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- E. Filiot, I. Jecker, C. Löding and S. Winter, “On Equivalence and Uniformisation Problems for Finite Transducers”, in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, LIPIcs 55, paper 125, pp. 125:1–125:14, 2016, doi:[10.4230/LIPIcs.ICALP.2016.125](https://doi.org/10.4230/LIPIcs.ICALP.2016.125): Section 3, the definition of $k$-delay resynchronizers, Proposition 8 (they are rational), and Theorem 11 (bounded delay suffices for real-time transducers).
- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Theorem 8, restating the result for origin semantics. The numbering is Theorem 11 in arXiv:1906.08688v2.
