# Variation-of-parameters representation for product-formula error

For any $C^1$ family $S(t)$ with $S(0) = I$ approximating $e^{-itH}$ on a finite-dimensional Hilbert space, the additive error satisfies the variation-of-parameters identity $S(t) - e^{-itH} = \int_0^t e^{-i(t-s)H} \bigl(S'(s) + i H S(s)\bigr)\,ds$.

Let $H$ be a Hermitian operator on a finite-dimensional complex Hilbert space $\mathcal{H}$, and let $S : \mathbb{R} \to \mathcal{L}(\mathcal{H})$ be a continuously differentiable family of operators with $S(0) = I$. Define the *additive error* $E(t) = S(t) - e^{-itH}$ and the *residual generator defect* $R(s) = S'(s) + i H S(s)$.

(Duhamel / variation-of-parameters identity) For every $t \in \mathbb{R}$,

$$
S(t) - e^{-itH} = \int_0^t e^{-i(t - s)H} \bigl(S'(s) + i H S(s)\bigr)\,ds,
$$

and therefore, since $e^{-i(t-s)H}$ is unitary,

$$
\bigl\|S(t) - e^{-itH}\bigr\| \le \int_0^{|t|} \bigl\|S'(\operatorname{sgn}(t)\,u) + i H S(\operatorname{sgn}(t)\,u)\bigr\|\,du.
$$

## Proof sketch

Differentiate $f(s) = e^{isH} S(s)$ on $[0, t]$: $f'(s) = e^{isH}(S'(s) + i H S(s))$ and $f(0) = I$. Integrating from $0$ to $t$ and multiplying on the left by $e^{-itH}$ gives the identity, and unitarity of $e^{-i(t-s)H}$ gives the norm bound.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Appendix A, Lemma A.1 (the variation-of-parameters formula; Section II.B, Lemma 1 in arXiv:1912.08854). <https://doi.org/10.1103/PhysRevX.11.011020>
