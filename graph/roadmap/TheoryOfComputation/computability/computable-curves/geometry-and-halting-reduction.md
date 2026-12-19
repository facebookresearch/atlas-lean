# Geometry and halting reduction for the Gu–Lutz–Mayordomo curve

This node covers the ingredients of the proof of Theorem 3.2 for the position $\mathbf s$, velocity $\mathbf v$ and acceleration $\mathbf a$ of Construction 3.1. They address two different questions: how the particle traces its image $\Gamma$, and what can be recovered from another parametrization of that same image.

## Expansion

- Separate the horizontal and vertical motion estimates (Observations 3.3–3.4 and Lemmas 3.5–3.6), the simplicity and endpoint description (Corollary 3.7), and smoothness away from $\mathbf s(1)$ (Lemma 3.10).
- Separate the Lipschitz bounds for $\mathbf a,\mathbf v,\mathbf s$ (Lemma 3.8), finiteness of the length traveled including retracings (Corollary 3.9), and the polynomial-time computations of the three functions and the length traveled (Lemma 3.11).
- For a parametrization $f$ of $\Gamma$ with bounded retracing and a computable modulus of uniform continuity, the reduction in Lemma 3.12 decides the diagonal halting set $K=\{n:\tau(n)<\infty\}$ with an oracle for the vertical coordinate of $f$. Separate this reduction from the effective modulus for a computable function and the use of undecidability in the proof of Theorem 3.2(4).

## Depends on

- [The Gu–Lutz–Mayordomo plane curve](gu-lutz-mayordomo-plane-curve.md)
- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

- [The diagonal halting set is undecidable](diagonal-halting-set-is-undecidable.md)
- [A computable modulus for a bit-computable parametrization](computable-modulus-on-the-unit-interval.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§3, Construction 3.1(3), Observations 3.3–3.4, Lemmas and Corollaries 3.5–3.12, and the proof of Theorem 3.2](https://arxiv.org/abs/0802.4312v2).
