# Length estimates for cautious polygonal approximations

This node covers the estimates relating the longest paths in Euclidean minimum spanning trees of finite samples to the intrinsic length of a simple rectifiable curve $\Gamma=\gamma([0,1])\subseteq\mathbb R^n$. The continuous parametrization $\gamma$ need not be injective.

## Expansion

- Separate the shrinking-neighborhood estimate of Lemma 4.8 from its two-point extension in Lemma 4.9. In Lemma 4.9, for $p_1,p_2$ in the closed $\epsilon$-neighborhood of $\Gamma$, take the infimum of the lengths of simple rectifiable curves in that neighborhood containing both points. The supremum of these infima over $p_1,p_2$ tends to $\mathcal H^1(\Gamma)$ as $\epsilon\downarrow0$.
- For dissections of $[0,1]$ whose mesh tends to zero, Theorem 4.10 gives convergence to $\mathcal H^1(\Gamma)$ of the lengths of the longest paths in minimum Euclidean spanning trees on the exact image samples.
- Keep the rational-sample estimates separate. For the path $L_r$ returned by the cautious approximator at precision $r$, the proof of Theorem 4.11 shows that $\mathcal H^1(L_r)-2^{-r}$ is computable from $r$, is at most $\mathcal H^1(\Gamma)$, and tends to $\mathcal H^1(\Gamma)$.

## Depends on

- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)
- [Cautious polygonal approximation of a computable curve](cautious-polygonal-approximator.md)

## Proof depends on

- [Hausdorff limits in the shrinking-neighborhood length estimate](hausdorff-limits-in-the-length-estimate.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§4, Lemma 4.9, Theorem 4.10, and the estimates in the proof of Theorem 4.11](https://arxiv.org/abs/0802.4312v2).
