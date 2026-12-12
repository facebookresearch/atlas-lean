# An interactive proof for the exact number of 3-CNF models

Let $\#\mathrm{SAT}_D$ consist of the pairs $\langle\varphi,K\rangle$ in
which $\varphi$ is a 3-CNF formula on $n$ Boolean variables and the natural
number $K$ is the number of satisfying assignments in $\{0,1\}^n$. This
language is in $\mathsf{IP}$: a probabilistic polynomial-time verifier can
check the claimed count by interacting with a prover.

## Proof sketch

Arithmetize the formula and use its Boolean sum as the claimed count. For a
count in $[0,2^n]$, working modulo a prime $p>2^n$ does not lose the integer
value. For $n\ge 1$, the Arora–Barak draft has the prover send a prime
$2^n<p\le 2^{2n}$ and the verifier test primality. With $m$ clauses the
polynomial has total degree at most $3m$.

Here is the recursive sum check in their proof. Let $g$ be the current
polynomial in $t$ remaining variables over $\mathbb F_p$, and $k$ the claimed
sum. For $t>1$ the prover sends a univariate polynomial $s$ of degree at
most the degree bound for $g$, claimed to be

$$
s(X)=\sum_{b\in\{0,1\}^{t-1}}g(X,b).
$$

The verifier rejects unless $s(0)+s(1)=k$. It chooses a fresh uniformly
random $a\in\mathbb F_p$ and checks recursively that $g(a,\cdot)$ has sum
$s(a)$. With one variable left it checks $g(0)+g(1)=k$ itself. An honest
prover always passes. For a false sum, a false partial-sum polynomial that
passes the endpoint check must agree with the true one at the random point
to turn the claim into a true one. The univariate root bound controls this
probability round by round.

## Expansion

A formal verifier must specify its inputs when $n=0$, its treatment of counts
outside $[0,2^n]$, and its checks on the prime and on the degree of each
message. The soundness estimate for the chosen field must give the required
constant error for the specified input encoding and size bounds.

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
