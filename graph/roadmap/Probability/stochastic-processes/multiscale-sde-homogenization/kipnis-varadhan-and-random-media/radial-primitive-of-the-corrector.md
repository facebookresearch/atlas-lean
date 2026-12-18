# The corrector as a radial primitive

Let $a$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with $\mathbb E[\lambda^{-1}+\Lambda]<\infty$ for its positive lower and upper bounds. Let $U^i$ be the energy projection of the $i$th coordinate vector $e_i$ onto the potential fields, $1\le i\le d$.

Set $c_i(0,\omega)=0$ and use the radial integral

$$
c_i(x,\omega)=\int_0^1 x\cdot U^i(\tau_{tx}\omega)\,dt.
$$

For each fixed $x$ the integral exists almost surely and has mean zero. For almost every $\omega$, $c_i(\cdot,\omega)$ is locally integrable and its weak gradient is $U^i(\tau_x\omega)$ almost everywhere in $x$. The corresponding harmonic coordinate uses the sign $x_i-c_i(x,\omega)$. The almost sure assertion for a fixed $x$ does not specify a common version at all points of a sample path.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)

## Proof depends on

- [Spatial curl of a stationary potential field](spatial-curl-of-potential-fields.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §4.1, definition before Proposition 4.2, Proposition 4.2 and (4.3), pp. 1555–1556; §4.2 for the sign.
