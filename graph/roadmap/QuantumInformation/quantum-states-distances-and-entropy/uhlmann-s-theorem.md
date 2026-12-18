# Uhlmann's theorem

Let $\rho, \sigma$ be density operators on $\mathcal{X}$ and let $\mathcal{Y}$ be a space with
$\dim\mathcal{Y} \ge \max(\operatorname{rank}\rho, \operatorname{rank}\sigma)$. For every purification
$u \in \mathcal{X} \otimes \mathcal{Y}$ of $\rho$,

$$F(\rho, \sigma) = \max\{ |\langle u, v\rangle| : v \in \mathcal{X} \otimes \mathcal{Y} \text{ a purification of } \sigma\}.$$

## Expansion

- Prove that, for the [operator-vector correspondence](operator-vector-correspondence.md) $\operatorname{vec}:\mathrm{L}(\mathcal Y,\mathcal X)\to\mathcal X\otimes\mathcal Y$, $(\mathbb 1_{\mathcal X}\otimes U)\operatorname{vec}(A)=\operatorname{vec}(AU^{\mathsf T})$ for $A\in\mathrm{L}(\mathcal Y,\mathcal X)$ and a [unitary operator](../quantum-foundations/unitary-evolution-and-elementary-gates.md) $U$ on $\mathcal Y$ (stated without proof in Watrous, 2019, Chapter 1, equation (1.132), p. 24).
- Prove that $\langle\operatorname{vec}(A),\operatorname{vec}(B)\rangle=\operatorname{Tr}(A^*B)$ for $A,B\in\mathrm{L}(\mathcal Y,\mathcal X)$ (stated without proof in Watrous, 2019, Chapter 1, equation (1.131), p. 24).

## Depends on

- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md): isometry invariance and the unitary variational formula, with the maximising unitary rotated by a scalar to pass from the real part to the absolute value
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md): unitary equivalence of purifications
- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Operator-vector basis correspondence](operator-vector-basis-correspondence.md)
- [Partial trace of vectorized operators](partial-trace-of-vectorized-operators.md)
- [Fidelity of operator products](fidelity-of-operator-products.md)
- [Unitary evolution and elementary gates](../quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 3.22. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 9.2.1. <https://arxiv.org/pdf/1106.1445v8>
