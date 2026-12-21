# Evaluation of binomial terms

Let $S$ be a set of variable names. A binomial term over $S$ is a finite expression with the following formation rules:

- Each $s\in S$ and each of the constants $0,1$ is a term.
- From terms $u,v$ one may form $u+v$, $uv$ and $-u$.
- For any term $u$ and any fixed integer $n\geq 0$, one may form $\binom{u}{n}$.

Let $A$ be a commutative ring with identity whose additive group is torsion-free. Assume that for each $x\in A$ and each integer $n\geq 0$ there is a $y\in A$ satisfying

$$
n!\,y=\prod_{i=0}^{n-1}(x-i\cdot 1).
$$

This is the binomial ring convention. Write $\binom{x}{n}$ for the unique such $y$, with the empty product equal to $1$.

Given an assignment $a:S\to A$, the value $t_A(a)$ of a term $t$ is defined recursively. A variable $s$ has value $a(s)$, and the constants have their values in $A$. At each operation apply the indicated ring operation or binomial coefficient to the values of its arguments.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Sources

- Q. Xantcha, [*Polynomiality*](https://www2.math.su.se/reports/2009/2/2009-2.pdf), Stockholm University, Research Reports in Mathematics 2009:2, Chapter 1, §8, pp. 18–19, the term algebra before Theorem 7 and substitution in its proof.
- G. Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* (2024), §1, Definition 1.1 and Notation 1.2, p. 3 of the author's copy.
