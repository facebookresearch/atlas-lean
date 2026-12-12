# A polynomial-time complete invariant for finite-field row spaces

Over the represented finite field $\mathbb F_q$, a $d$-dimensional subspace of $\mathbb F_q^m$ is given by a $d\times m$ matrix whose rows form a basis. Use the same encoding of field elements and the same coordinate order for all matrices being compared, with field arithmetic computable in polynomial time. Sending a generator matrix $A$ to its reduced row echelon form $R(A)$ is computable in time polynomial in the input length. It is a complete invariant for the represented subspace: for any two such matrices $A$ and $B$,

$$
R(A)=R(B)\quad\Longleftrightarrow\quad\operatorname{rowspan}(A)=\operatorname{rowspan}(B).
$$

## Depends on

- [Complete invariant of a representation](../complete-invariant-of-a-representation.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Uniqueness of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/is-reduced-row-echelon-unique-of-row-equ.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, §6: the complete invariant immediately before Corollary 6.1, and its application to flattened matrix bases before Corollary 6.4.
