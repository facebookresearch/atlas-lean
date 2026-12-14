# Fidelity of operator products

Let $X$ and $Y$ be complex Euclidean spaces and let $A,B\in\mathrm{L}(Y,X)$ be linear operators from $Y$ to $X$. Write $*$ for the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md), $\|\cdot\|_1$ for the trace norm, and $F(P,Q)=\|\sqrt{P}\sqrt{Q}\|_1$ for the root fidelity of positive semidefinite operators $P,Q$, where $\sqrt{P}$ and $\sqrt{Q}$ are their positive square roots. Then

$$
F(AA^*,BB^*)=\|A^*B\|_1.
$$

## Expansion

Two facts used in the proof need their own pages: the positive square root of $\begin{pmatrix}AA^*&0\\0&0\end{pmatrix}$ is $\begin{pmatrix}\sqrt{AA^*}&0\\0&0\end{pmatrix}$, by uniqueness of positive square roots, so the operators $P$ and $Q$ of the block polar decomposition identities are these block square roots; and the trace norm of $\begin{pmatrix}X&0\\0&0\end{pmatrix}$ equals $\|X\|_1$. With them, $F(AA^*,BB^*)=\|PQ\|_1=\|U^*PQV\|_1=\|A^*B\|_1$ by unitary invariance of the trace norm.

## Depends on

- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Block polar decomposition identities](block-polar-decomposition-identities.md)
- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md): isometry invariance

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Lemma 3.21, equations (3.140)–(3.144), p. 151. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
