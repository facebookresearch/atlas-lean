# The number of simple modules equals the codimension of the p-power commutator subspace

Let $A$ be a finite-dimensional algebra over a field $k$ of [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $p$, where $p$ is [prime](../../../NumberTheory/primes-primality/prime-number.md), and suppose $k$ is a splitting field for $A$, that is, every simple $A$-module $U$ has $\operatorname{End}_A(U) = k$. Let $S$ be the linear span in $A$ of all commutators $ab - ba$ with $a, b \in A$, and let $T = \{r \in A : r^{p^n} \in S \text{ for some integer } n > 0\}$. Then the number of isomorphism classes of [simple modules](../../../Algebra/modules/simple-module.md) over $A$ equals the codimension of $T$ in $A$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Elements with a p-power in the commutator span form a subspace containing it](p-power-subspace-of-the-commutator-span.md)
- [The commutator subspace of a matrix algebra is the trace-zero matrices](commutator-subspace-of-a-matrix-algebra.md)

## Expansion

- Prove that $\operatorname{Rad}(A)$ is nilpotent (Webb, 2016, §6.3, Proposition 6.3.2(3)(c), p. 91).
- Prove that $A/\operatorname{Rad}(A)$ is isomorphic to a direct sum of matrix algebras $M_{n_i}(k)$, one for each isomorphism class of simple $A$-modules, when $k$ is a splitting field for $A$ (Webb, 2016, §9.2, Proposition 9.2.5, p. 142).

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §9.3, Proposition 9.3.3 and proof, p. 146.
