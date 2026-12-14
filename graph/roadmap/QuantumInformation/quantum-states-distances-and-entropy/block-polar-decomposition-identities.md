# Block polar decomposition identities

Let $X$ and $Y$ be complex Euclidean spaces and let $A,B\in\mathrm{L}(Y,X)$ be linear operators from $Y$ to $X$. Write $*$ for the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md). There exist positive semidefinite operators $P,Q$ on $X\oplus Y$ and unitary operators $U,V$ on $X\oplus Y$ such that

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

## Expansion

Two steps need their own pages. First, the left polar form $M = PU$ of a square operator $M$, with $P$ positive semidefinite and $U$ unitary, comes from the linked polar decomposition applied to $M^*$, followed by taking adjoints. Second, for $M=\begin{pmatrix}0&A\\0&0\end{pmatrix}=PU$ and $N=\begin{pmatrix}0&B\\0&0\end{pmatrix}=QV$, the relations $P^2=MM^*$, $U^*P=M^*$ and $QV=N$, with the block products $MM^*=\begin{pmatrix}AA^*&0\\0&0\end{pmatrix}$ and $M^*N=\begin{pmatrix}0&0\\0&A^*B\end{pmatrix}$, give the displayed identities.

## Depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)
- [Unitary evolution and elementary gates](../quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md): the form with the positive semidefinite factor on the left, obtained by applying polar decomposition to the adjoint

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equations (1.157)–(1.158), p. 30; Lemma 3.21, equations (3.141)–(3.143), p. 151. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
