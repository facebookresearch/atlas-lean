# Block polar decomposition identities

Let $X$ and $Y$ be complex Euclidean spaces and let $A,B\in\mathrm{L}(Y,X)$ be [linear operators](../../Algebra/modules/linear-map.md) from $Y$ to $X$. Write $*$ for the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md). There exist positive semidefinite operators $P,Q$ on $X\oplus Y$ and [unitary operators](../quantum-foundations/unitary-evolution-and-elementary-gates.md) $U,V$ on $X\oplus Y$ such that

$$
\begin{pmatrix}0&A\\0&0\end{pmatrix}=PU,
\qquad
\begin{pmatrix}0&B\\0&0\end{pmatrix}=QV,
$$

and

$$
P^2=\begin{pmatrix}AA^*&0\\0&0\end{pmatrix},
\qquad
Q^2=\begin{pmatrix}BB^*&0\\0&0\end{pmatrix},
\qquad
U^*PQV=\begin{pmatrix}0&0\\0&A^*B\end{pmatrix}.
$$

All blocks are with respect to the direct sum $X\oplus Y$.

## Depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)
- [Unitary evolution and elementary gates](../quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Linear map](../../Algebra/modules/linear-map.md)

## Proof depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)

## Expansion

- Prove that every operator $Z$ on a complex Euclidean space can be written $Z=PW$ with $P$ positive semidefinite and $W$ unitary, by applying the [polar decomposition](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md) to $Z^*$ (stated without proof in Watrous, 2019, Chapter 1, equation (1.158), p. 30).
- Prove that $P,Q,U,V$ as in the statement exist, by writing each of the two block operators in the form $Z=PW$ of the previous step (Watrous, 2019, proof of Lemma 3.21, equation (3.141), p. 151).
- Prove that $P^2$, $Q^2$ and $U^*PQV$ are given by the displayed block matrices (stated without proof in Watrous, 2019, proof of Lemma 3.21, equations (3.142)–(3.143), p. 151).

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equations (1.157)–(1.158), p. 30; Lemma 3.21, equations (3.141)–(3.143), p. 151. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- Version read: the author's online copy at the link above (PDF of 21 March 2019), SHA-256 c8f30116586435fc265273b09ca2d63f4912a5d4b8901db1ada84b03373c6325.
