# A polynomial-time computable simple plane curve of finite noncomputable length

There exists a simple rectifiable curve $\Gamma\subseteq\mathbb R^2$, smooth except at one endpoint, that admits a polynomial-time computable parametrization $\mathbf s:[0,1]\to\mathbb R^2$ and whose intrinsic length $L=\mathcal H^1(\Gamma)$ is lower semicomputable but not computable. Thus $L$ is the limit of a computable increasing sequence of rationals, but no algorithm, on every input $k\in\mathbb N$, outputs a dyadic rational $d_k$ with $|L-d_k|<2^{-k}$.

The witness is the Gu–Lutz–Mayordomo curve. The length in the conclusion is that of the image, not the total distance traveled by $\mathbf s$ with retracings counted.

## Depends on

- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

- [The Gu–Lutz–Mayordomo plane curve](gu-lutz-mayordomo-plane-curve.md)
- [Every computable parametrization of the Gu–Lutz–Mayordomo curve has unbounded retracing](unavoidable-unbounded-retracing.md)
- [The intrinsic length of a computably parametrized simple rectifiable curve is lower semicomputable](lower-semicomputability-of-intrinsic-length.md)
- [The normalized constant-speed parametrization is computable relative to length](constant-speed-parametrization-relative-to-length.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§1, consequence (1); Theorems 3.2, 4.11 and 5.1 and the proof of Corollary 5.2](https://arxiv.org/abs/0802.4312v2).
- M. Yampolsky and I. O. Shevchenko, [“Computability of Brjuno-like functions”](https://doi.org/10.4153/S0008414X2510179X), *Canadian Journal of Mathematics* (2025), [§1, computable and left-computable reals](https://arxiv.org/abs/2501.04195v1).
