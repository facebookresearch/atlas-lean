# Spatial curl of a stationary potential field

For a stationary ergodic symmetric conductivity on $\mathbb R^d$ with integrable upper bound and integrable reciprocal lower bound, let $V$ belong to the energy closure of horizontal gradients. Then $\mathbb E[V]=0$. For almost every environment $\omega$ the spatial field $x\mapsto V(\tau_x\omega)$ is curl-free in distributions: for $1\le i,j\le d$ and every $\varphi\in C_c^\infty(\mathbb R^d)$,

$$
\int_{\mathbb R^d} V_i(\tau_x\omega)\partial_j\varphi(x)\,dx
=\int_{\mathbb R^d} V_j(\tau_x\omega)\partial_i\varphi(x)\,dx.
$$

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)

## Proof depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §4.1, Lemma 4.1, pp. 1553–1554.
