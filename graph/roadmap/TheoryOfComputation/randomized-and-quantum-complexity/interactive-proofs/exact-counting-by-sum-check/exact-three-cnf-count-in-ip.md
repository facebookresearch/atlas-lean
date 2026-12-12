# An interactive proof for the exact number of 3-CNF models

Encode the formula as $\langle 1^n,\varphi\rangle$, with $n\ge 0$ in unary
and $\varphi$ a CNF formula with at most three literals per clause over
$x_1,\ldots,x_n$. For a natural number $K$ written in binary, the language
$\#\mathrm{SAT}_D$ consists of the triples $\langle 1^n,\varphi,K\rangle$
for which exactly $K$ assignments in $\{0,1\}^n$ satisfy $\varphi$. Every
declared variable is counted, including unused ones. An empty clause is
false and the empty conjunction is true.

This language belongs to $\mathsf{IP}$: it has an interactive proof with a
probabilistic polynomial-time verifier.

## Expansion

For a proof via prime-field sum-check, the field must do two different
jobs: distinguish the possible integer counts and give soundness error at
most $1/3$ for the permitted polynomial degrees and number of rounds.
A verifier specification must justify both for every valid input, including
small $n$, and specify how out-of-range counts, invalid primes and messages
above the degree bound are rejected. The $2^n<p\le 2^{2n}$ interval in the
Arora–Barak draft is not used here as a uniform soundness guarantee.

## Depends on

- [The three-literal clause bound](../../../np-completeness/satisfiability/3-satisfiability/is3.md)
- [Satisfaction of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies-3.md)
- [Counting assignments over a fixed variable range](../../../../Logic/propositional-logic/model-count-preserving-cnf-transformations/card-satisfying-fin.md)
- [The class IP](../../../complexity-classes/time-and-space-complexity-classes/ip.md)

## Proof depends on

- [The Boolean sum and total-degree bound for the 3-CNF polynomial](boolean-sum-counts-models.md)
- [Bertrand's postulate](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/bertrand-postulate.md)
- [Polynomial-time primality testing](../../../polynomial-time-problems/aks-primality-test/primes-in-p.md)
- [The sum-check protocol](../the-sum-check-protocol.md)
- [The agreement bound for univariate polynomials](../../arthur-merlin-and-merlin-arthur-classes/one-variable-boolean-sum-check/card-agree-le.md)

## Sources

- V. Kabanets, [*Complexity Theory*, Lecture 15](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec15.pdf), July 6, 2017, §2, Theorem 1 (the 3-CNF counting protocol).
- S. Arora, [*Interactive Proofs*, Princeton COS 522, Lecture 12](https://users.cs.duke.edu/~reif/courses/complectures/Arora/lec1213.pdf), Theorem 3 and the recursive sum-check protocol, pp. 5–7 (with a different choice of prime).
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §8.5.2, Theorem 8.18, equations (6)–(10), pp. 158–160.
