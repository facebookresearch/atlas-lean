# Knapsack pseudo-expectation

There is an absolute constant $c>0$ with the following property. Let $m\ge1$ be an integer and $0<s\le m/2$ a real number, not necessarily an integer, and put $D=\lfloor cs\rfloor$. Then there is a degree-$D$ [pseudo-expectation](../../lasserre-hierarchy/pseudo-expectation.md) $\tilde{\mathbb E}$ in the variables $x_1,\dots,x_m$ for the equation

$$
\sum_{j=1}^m x_j-s=0,
$$

and it takes the values

$$
\tilde{\mathbb E}\Bigl[\prod_{j\in S}x_j\Bigr]=\frac{s(s-1)\cdots(s-|S|+1)}{m(m-1)\cdots(m-|S|+1)}\qquad(S\subseteq\{1,\dots,m\},\ |S|\le D).
$$

## Expansion

The equations hold by the formula; the work is the positivity on squares. A good expansion adds a page for each step of the cited notes and links it under the proof dependencies:

- the reduction of positivity to squares of homogeneous polynomials (Lemma 2);
- the eigenvalues of the matrices $P_t$ of the Johnson scheme (Lemma 9);
- the expansion of the moment matrix as a combination of the matrices $P_t$ with nonnegative coefficients (Lemma 11).

## Depends on

- [Degree-$d$ pseudo-expectation](../../lasserre-hierarchy/pseudo-expectation.md)

## Related topics

- [Grigoriev's Sum-of-Squares degree lower bound for Boolean Knapsack](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/grigoriev-knapsack-sos-degree-lower-bound.md): the bound on refutations that such a functional gives.

## Sources

- B. Barak and D. Steurer, [*Integrality Gap for the Knapsack Problem*](https://www.sumofsquares.org/public/lec-lowerbound-knapsack.pdf), lecture notes, Theorem 1, p. 1, the formula (3), p. 2, and Lemmas 2, 9 and 11, pp. 2–5.
- D. Grigoriev, "Complexity of Positivstellensatz proofs for the knapsack", *Computational Complexity* 10 (2001), 139–154, <https://doi.org/10.1007/s00037-001-8192-0>, to which the notes credit the theorem (not read; unverified).
