# Artin–Rees for a stable filtration

Suppose $A$ is a commutative Noetherian ring with identity, $I$ is an ideal of $A$, and
$M$ is a finitely generated $A$-module with a stable $I$-filtration $(F_n)_{n\geq0}$.
For any submodule $N\subseteq M$, the submodules $N\cap F_n$ form a stable $I$-filtration of $N$.
Thus there is an index $c\geq0$ such that

$$
N\cap F_{n+1}=I(N\cap F_n) \qquad(n\geq c).
$$

## Remarks

More generally, intersecting a stable filtration of $M$ termwise with any $I$-filtration of $M$ leaves it stable. For the submodule statement take the second filtration to be constantly $N$; the resulting stages are $F_n\cap N$, with zeroth stage $N$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), Lemma 20.18, p. 105.
- Formal statement: [Ideal.Filtration.Stable.inter_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L374 "Ideal.Filtration.Stable.inter_right").
