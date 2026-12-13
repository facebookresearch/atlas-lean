# The dimension formula for a Schur module

Let $k$ be an algebraically closed field of characteristic zero and $V$ an $N$-dimensional $k$-vector space. Let $\lambda$ be a partition of $n$ with at most $N$ parts, padded with zeros to length $N$. The multiplicity space $L_\lambda(V)=\operatorname{Hom}_{S_n}(P_\lambda,V^{\otimes n})$ of the Specht module $P_\lambda$ has dimension

$$
\dim_k L_\lambda(V)=\prod_{1\le i<j\le N}\frac{\lambda_i-\lambda_j+j-i}{j-i}.
$$

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The Schur functor attached to a symmetric-group representation](schur-functor.md)
- [Permutation action of the symmetric group on tensor powers](sym-action.md)
- [Young's lattice](../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md)

## Proof depends on

- [Schur modules: vanishing and the Weyl character formula](weyl-character-formula.md)
- [Principal specialization of a Schur polynomial](principal-specialization.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.22, dimension formula in Theorem 5.22.1, p. 132. (not read; unverified)
