# The normalized constant-speed parametrization is computable relative to length

Let $\Gamma=\gamma^*([0,1])\subseteq\mathbb R^n$ be a simple rectifiable curve, with a computation of the parametrization $\gamma^*$ and a computable modulus of its uniform continuity. The map $\gamma^*$ need not be one-to-one. Write $L=\mathcal H^1(\Gamma)$, and let $O_L:\mathbb N\to\mathbb Q$ be any oracle satisfying $|O_L(k)-L|\le 2^{-k}$ for every $k$.

Fix either orientation of $\Gamma$. Its normalized constant-speed parametrization is the one-to-one parametrization $g:[0,1]\to\mathbb R^n$ in that direction for which the initial subarc $g([0,t])$ has length $tL$ for every $t\in[0,1]$. Then $g$ is computable with oracle $O_L$.

## Depends on

- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

- [Cautious polygonal approximation of a computable curve](cautious-polygonal-approximator.md)
- [Length estimates for cautious polygonal approximations](polygonal-length-estimates.md)
- [The intrinsic length of a computably parametrized simple rectifiable curve is lower semicomputable](lower-semicomputability-of-intrinsic-length.md)
- [Recovering arclength positions from polygonal paths](polygonal-arclength-position-estimates.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [Theorem 5.1; §1 for the normalized parametrization and its two orientations](https://arxiv.org/abs/0802.4312v2).
