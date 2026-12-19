# The corrector with zero unit-ball average

Let $a(x,\omega)=A(\tau_x\omega)$ for a measurable ergodic measure-preserving $\mathbb R^d$-action on a probability space. Assume that $A$ is symmetric, stochastically continuous at zero and has deterministic bounds $|A\xi|\le\Lambda|\xi|$ and $\xi^\top A\xi\ge\lambda|\xi|^2$ almost surely for all $\xi\in\mathbb R^d$, with $0<\lambda\le\Lambda<\infty$. Let $\Phi_i$ be the $L^2$ potential field satisfying $\mathbb E[A(e_i+\Phi_i)\cdot V]=0$ for every $V$ in the $L^2$ closure of horizontal gradients, where $e_i$ is the $i$th coordinate vector.

For each $1\le i\le d$, almost surely there is a unique $\phi_i\in H^1_{\mathrm{loc}}(\mathbb R^d)$ with zero integral on $B_1(0)$ and weak gradient $\nabla\phi_i(x)=\Phi_i(\tau_x\omega)$ almost everywhere. For every $\psi\in C_c^\infty(\mathbb R^d)$,

$$
\int_{\mathbb R^d} a(x,\omega)(e_i+\nabla\phi_i(x))\cdot\nabla\psi(x)\,dx=0.
$$

Here $H^1_{\mathrm{loc}}$ requires local square integrability of the function and its first weak derivatives. The normalization is by an average, not evaluation at zero.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)

## Sources

- B. Fehrman, [*Stochastic homogenization*](https://www.math.lsu.edu/~fehrman/Stochastic_homogenization_2020.pdf), Oxford lecture notes, Spring 2020, §3, (3.8)–(3.11), p. 24, and Propositions 3.4–3.6, pp. 28–30, including (3.18).

## Related topics

- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
