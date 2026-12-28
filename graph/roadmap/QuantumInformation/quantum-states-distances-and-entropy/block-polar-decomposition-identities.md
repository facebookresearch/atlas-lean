# Block polar decomposition identities

Let $X$ and $Y$ be complex Euclidean spaces and let $A,B\in\mathrm{L}(Y,X)$ be [linear operators](../../Algebra/modules/linear-map.md) from $Y$ to $X$. Write $*$ for the [adjoint](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md). There exist positive semidefinite operators $P,Q$ on $X\oplus Y$ and [unitary operators](../quantum-foundations/unitary-evolution-and-elementary-gates.md) $U,V$ on $X\oplus Y$ such that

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

- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Unitary evolution and elementary gates](../quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Linear map](../../Algebra/modules/linear-map.md)
- [Orthogonal sum](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/orthogonal-sum/orthogonal-sum.md): the space $X\oplus Y$.
- [Positive operator on a real or complex inner product space](../../Analysis/operator-theory/bounded-operators/positive-operator-hilbert.md): positive semidefiniteness of $P$ and $Q$.

## Proof depends on

- [Left polar decomposition on a complex Euclidean space](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/polar-decomposition-theorem/left-polar-decomposition.md): the two block factorizations $PU$ and $QV$.
- [Adjoint of a composition of bounded operators](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/adjoint-comp.md): adjoints of the factorizations and of the off-diagonal blocks.
- [Adjoint of the inclusion of $Y$](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/orthogonal-sum/adjoint-inr.md): the $AA^*$ and $BB^*$ blocks of $P^2$ and $Q^2$.
- [Adjoint of the inclusion of $X$](../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/orthogonal-sum/adjoint-inl.md): the $A^*B$ block of $U^*PQV$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equations (1.157)–(1.158), p. 30; Lemma 3.21, equations (3.141)–(3.143), p. 151. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- Version read: the author's online copy at the link above (PDF of 21 March 2019), SHA-256 c8f30116586435fc265273b09ca2d63f4912a5d4b8901db1ada84b03373c6325.
