# The coefficient determinant of a binary biquadratic under substitution

For a column $x=(x_0,x_1)^{\mathsf T}$ of indeterminates write $q(x)=(x_0^2,x_0x_1,x_1^2)^{\mathsf T}$. Let $x,t$ be two such independent pairs and let $b(x,t)=q(x)^{\mathsf T}Bq(t)$ for a complex $3\times3$ matrix $B$. For complex $2\times2$ matrices $U,W$ and a scalar $c\in\mathbb C$, write $c\,b(Ux,Wt)=q(x)^{\mathsf T}B'q(t)$. Then

$$
\det B'=c^3(\det U)^3(\det W)^3\det B.
$$

In particular determinant-one substitutions with $c=1$ preserve the coefficient determinant. The middle monomial in each pair is unscaled.

## Depends on

- The nine products of the indicated quadratic monomials are a basis of the complex polynomials homogeneous of degree two in each of the two pairs.
- The determinant of a square matrix and ordinary matrix transposition.

## Proof depends on

- Determinants multiply under matrix multiplication and are unchanged by transposition.
- The determinant of a triangular matrix is the product of its diagonal entries. Every complex square matrix is triangular in some basis.

## Expansion

Check the coefficient convention in the source. Compute the determinant of the action on the three quadratic monomials before applying it to the two sides of the coefficient matrix.

## Sources

- Jean-Gabriel Luque and Jean-Yves Thibon, *The polynomial invariants of four qubits*, DOI 10.1103/PhysRevA.67.042303, for the invariant problem. The computation is derived here.
