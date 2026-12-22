# Two orientations of a Pauli frame

Let $A,B,C$ be an ordered triple of Hermitian $2\times2$ complex matrices. Assume each squares to $I$ and any two distinct members anticommute. In some orthonormal spin basis their matrices are $X,Y,\varepsilon Z$, respectively, where

$$X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad Y=\begin{pmatrix}0&-i\\ i&0\end{pmatrix},\qquad Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad \varepsilon\in\{1,-1\}.$$

The two signs are inequivalent under a simultaneous unitary change of spin basis.

## Depends on

- [Pauli Matrix4](../../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md): the three spatial Pauli matrices are the nonidentity members of the standard spinor symbols.
- [Adjoint of a bounded operator between Hilbert spaces](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): for complex matrices the adjoint is conjugate transpose. Here $A^*=A$ and similarly for $B,C$; a unitary change of coordinates conjugates all three matrices by the same unitary.

## Proof depends on

- [Right Inner map map](../../../../../Analysis/operator-algebras/hilbert-c-star-modules/unitary/right-inner-map-map.md): over the scalar algebra $\mathbb C$, a unitary preserves lengths. Set $P=-iAB$. It is a Hermitian involution anticommuting with $A$. Its complementary projections $(I\pm P)/2$ give two orthogonal eigenspaces, interchanged isometrically by $A$; each is thus a line. Choose a unit vector $w$ on the positive line and use the orthonormal basis $(w,Aw)$. In it $P=Z$, $A=X$, and $B=iAP=Y$.
- [Every matrix is a combination of Pauli operators](../../../../../QuantumInformation/quantum-error-correction/stabilizer-formalism/pauli-expansion-of-a-matrix.md): in this basis expand $C$ in $I,X,Y,Z$. Its anticommutators with $X$ and $Y$ force the coefficients of $I,X,Y$ to vanish. Then $C^2=I$ leaves $C=\pm Z$. The product $ABC=i\varepsilon I$ is unchanged by unitary conjugation, so the two signs cannot represent the same ordered triple in different spin bases.

## Remarks

The source's claims beyond the statement above.

Ivrii, §14.3.3, (14.3.6) and Remark 14.3.1, printed p. 399, uses the triple in the operator $\sum_{k=1}^{3}\big(-i\hbar\partial_{x_k}-eA_k(x)\big)\sigma_k$, and notes that the form with $-\sigma_3$ is brought to the standard one by replacing the coordinate $x_3$ with $-x_3$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=409), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §14.3.3, (14.3.5)–(14.3.9) and Remark 14.3.1, printed p. 399. The remark gives the canonical matrices with the qualification about the sign of the third matrix and the spatial reflection. The product invariant and basis construction independently verify that qualification.
