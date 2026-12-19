# Ground state representation of the Dirichlet integral

Let $\Omega\subseteq\mathbb R^d$ be open, $d\ge1$, let $f\in C^2(\Omega;\mathbb R)$ be strictly positive, and fix $\alpha\in\mathbb R$. For $u\in C_c^\infty(\Omega;\mathbb C)$ put $v=f^{-\alpha}u$. With $\Delta=\sum_{j=1}^d\partial_j^2$ and Lebesgue measure,

$$
\int_\Omega |\nabla u|^2\,dx=
\int_\Omega\left(\alpha(1-\alpha)\frac{|\nabla f|^2}{f^2}-\alpha\frac{\Delta f}{f}\right)|u|^2\,dx
+\int_\Omega f^{2\alpha}|\nabla v|^2\,dx.
$$

## Depends on

- [Test function on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../Analysis/distributions/test-function-partition-of-unity.md)

## Sources

- Douglas Lundholm, [*Methods of Modern Mathematical Physics: Uncertainty and Exclusion Principles in Quantum Mechanics*](https://arxiv.org/pdf/1805.03063v1), KTH lecture notes, arXiv:1805.03063v1 (2018), §4.2.1, Proposition 4.7, (4.6)–(4.7), pp. 46–47.
