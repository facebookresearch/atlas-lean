# Potential projection in the conductivity inner product

Let $a$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with positive lower and upper bounds $\lambda,\Lambda$ such that $\mathbb E[\lambda^{-1}+\Lambda]<\infty$. On random vector fields with finite energy, modulo almost sure equality, put

$$
(U,V)_a=\mathbb E[U^\top aV].
$$

For a bounded measurable random variable $f$ and $\varphi\in C_c^\infty(\mathbb R^d)$, write $F(\omega)=\int f(\tau_x\omega)\varphi(x)\,dx$. Its horizontal gradient $DF$ has components given by the $L^2(\mathbb P)$ derivatives of $t\mapsto F\circ\tau_{t e_j}$ at zero, with $e_j$ the standard basis vectors.

Let $\mathcal V$ be the closed span of these gradients in the energy norm. Write $U^i$ for the orthogonal projection of the constant field $e_i$ onto $\mathcal V$ in this inner product, for $1\le i\le d$.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §4.1, (4.1) and the Weyl decomposition, pp. 1553–1554.

## Related topics

- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)
