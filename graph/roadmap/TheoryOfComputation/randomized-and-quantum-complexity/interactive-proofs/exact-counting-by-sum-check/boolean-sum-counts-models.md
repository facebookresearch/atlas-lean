# The Boolean sum of a 3-CNF polynomial counts its models

Let $\langle 1^n,\varphi\rangle$ encode a 3-CNF formula with $m$ clauses:
its unary header declares $n\ge 0$ variables, not all of which need occur.
Use the 3-CNF arithmetization, with $0$ for an empty clause and $1$ for an
empty conjunction. Its polynomial $P_\varphi$ has total degree at most
$3m$. On a Boolean vector $b$ it takes the value $1$ if $b$ satisfies
$\varphi$, and $0$
otherwise. In particular, for a prime $p$, the sum in $\mathbb F_p$ is

$$
\sum_{b\in\{0,1\}^n} P_\varphi(b)
= \#\{b\in\{0,1\}^n : b\text{ satisfies }\varphi\}\pmod p.
$$

The count is over the full set of $n$-bit assignments. When $p>2^n$, the
least nonnegative representative of the sum is the integer count itself.

## Expansion

The degree calculation and the Boolean evaluation of each clause factor are
separate proof obligations. The final sum must count all assignments of the
specified length, including choices for variables absent from the formula.

## Depends on

- [Arithmetization of a 3-CNF formula](arithmetize-three-cnf.md)
- [Satisfaction of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies-3.md)
- [Counting assignments over a fixed variable range](../../../../Logic/propositional-logic/model-count-preserving-cnf-transformations/card-satisfying-fin.md)
- [Finite sums](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Prime numbers](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Truth values of literals](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies.md)
- [Satisfaction of a clause](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies-2.md)

## Sources

- V. Kabanets, [*Complexity Theory*, Lecture 15](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec15.pdf), July 6, 2017, §2, Lemma 2 and the count identity immediately following it.
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §§8.5.1–8.5.2, pp. 158–159, equation (6).
- J. Thaler, [*Proofs, Arguments, and Zero-Knowledge*](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf), author's July 18, 2023 edition, §4.2, equation (4.8) and footnote 46 (the count modulo $p$).
