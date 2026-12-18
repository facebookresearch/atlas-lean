# Fidelity of operator products

Let $X$ and $Y$ be complex Euclidean spaces and let $A,B\in\mathrm{L}(Y,X)$ be [linear operators](../../Algebra/modules/linear-map.md) from $Y$ to $X$. Write $*$ for the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md), $\|\cdot\|_1$ for the [trace norm](density-matrices-and-fidelity/trace-norm-and-trace-distance.md), and $F$ for the [fidelity](density-matrices-and-fidelity/root-fidelity.md) of positive semidefinite operators. Then

$$
F(AA^*,BB^*)=\|A^*B\|_1.
$$

## Depends on

- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)
- [Linear map](../../Algebra/modules/linear-map.md)

## Proof depends on

- [Block polar decomposition identities](block-polar-decomposition-identities.md)
- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Expansion

- Prove that $F(AA^*,BB^*)=\bigl\|\sqrt{AA^*}\,\sqrt{BB^*}\bigr\|_1$, by the definition of the [fidelity](density-matrices-and-fidelity/root-fidelity.md) (Watrous, 2019, proof of Lemma 3.21, equation (3.144), p. 151).
- Prove that, with $P,Q,U,V$ as in the [block polar decomposition identities](block-polar-decomposition-identities.md), $\bigl\|\sqrt{AA^*}\,\sqrt{BB^*}\bigr\|_1=\|PQ\|_1$, since $P$ and $Q$ are the positive square roots of the block operators $P^2$ and $Q^2$ given there (Watrous, 2019, proof of Lemma 3.21, equations (3.142) and (3.144), p. 151).
- Prove that $\|PQ\|_1=\|U^*PQV\|_1$, by the invariance of the [trace norm](density-matrices-and-fidelity/trace-norm-and-trace-distance.md) under multiplication by unitary operators (Watrous, 2019, proof of Lemma 3.21, equation (3.144), p. 151).
- Prove that $\|U^*PQV\|_1=\|A^*B\|_1$, from the block form of $U^*PQV$ in the block polar decomposition identities (Watrous, 2019, proof of Lemma 3.21, equations (3.143)–(3.144), p. 151).

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Lemma 3.21, equations (3.140)–(3.144), p. 151. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- Version read: the author's online copy at the link above (PDF of 21 March 2019), SHA-256 c8f30116586435fc265273b09ca2d63f4912a5d4b8901db1ada84b03373c6325.
