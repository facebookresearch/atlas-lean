# Uhlmann's theorem

Let $\rho, \sigma$ be density operators on $\mathcal{X}$ and let $\mathcal{Y}$ be a space with
$\dim\mathcal{Y} \ge \max(\operatorname{rank}\rho, \operatorname{rank}\sigma)$. For every purification
$u \in \mathcal{X} \otimes \mathcal{Y}$ of $\rho$,

$$F(\rho, \sigma) = \max\{ |\langle u, v\rangle| : v \in \mathcal{X} \otimes \mathcal{Y} \text{ a purification of } \sigma\}.$$

## Expansion

Watrous, Theorem 3.22, equation (3.146), uses the action of a unitary on the second tensor factor under vectorization, the correspondence between vector and operator inner products, and the conversion of an operator inner product to the unitary trace-norm variational expression. These identities require separate statements and prerequisite pages.

## Depends on

- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Operator-vector basis correspondence](operator-vector-basis-correspondence.md)
- [Partial trace of vectorized operators](partial-trace-of-vectorized-operators.md)
- [Fidelity of operator products](fidelity-of-operator-products.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md): the unitary variational formula
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md): existence and unitary equivalence of purifications
- Watrous, Theorem 3.22, equation (3.146): the operator-vector overlap identities named in Expansion.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 3.22. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 9.2.1. <https://arxiv.org/pdf/1106.1445v8>
