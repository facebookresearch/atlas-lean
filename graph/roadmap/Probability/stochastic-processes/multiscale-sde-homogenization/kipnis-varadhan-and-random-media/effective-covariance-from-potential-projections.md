# The covariance matrix from the potential projections

Let $a$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with $\mathbb E[\lambda^{-1}+\Lambda]<\infty$ for its positive lower and upper bounds. Let $U^i$ be the energy projection of the $i$th coordinate vector $e_i$ onto the potential fields, $1\le i\le d$.

Define $D$ by $D_{ij}=2\mathbb E[(e_i-U^i)^\top a(e_j-U^j)]$. Then $D$ is positive definite. More precisely, for $\xi\in\mathbb R^d$,

$$
\xi^\top D\xi=2\inf_{V\in\mathcal V}\mathbb E[(\xi-V)^\top a(\xi-V)]
\ge\frac{2|\xi|^2}{\mathbb E[\lambda^{-1}]},
$$

where $\mathcal V$ is the energy closure of horizontal gradients. The normalization is for generator $\nabla\cdot(a^\omega\nabla)$.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)

## Proof depends on

- [Existence and uniqueness of the nearest point](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md)
- [Spatial curl of a stationary potential field](spatial-curl-of-potential-fields.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §4.1, Remark 4.1, Proposition 4.1 and (4.2), pp. 1554–1555.

## Related topics

- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)
