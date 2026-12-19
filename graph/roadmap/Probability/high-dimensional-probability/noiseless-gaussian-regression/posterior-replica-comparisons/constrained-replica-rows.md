# Gaussian rows constrained to equal replica labels

For natural $d,k,m$, let $u=(u_0,\dots,u_m)$ be vectors in Euclidean $\mathbb R^d$. Put $v_i=u_i-u_0$ for $1\le i\le m$, $E(u)=\operatorname{span}_{\mathbb R}\{v_1,\dots,v_m\}$ and $V(u)=\sqrt{\det(\langle v_i,v_j\rangle)_{i,j=1}^m}$. The constrained row law $\gamma_{k,u}$ is the law of the array obtained by projecting each of $k$ independent standard Gaussian vectors orthogonally onto $E(u)^\perp$. The comparison label is $Au_0$ for the resulting projected array $A$. No independence assumption on the realized $v_i$ is needed to define the law. A reciprocal of $V(u)$ in a comparison integral is taken in the extended nonnegative reals, with $0^{-1}=\infty$ there.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned differences, Gram volume and row projection](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L147-L171)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, §3.3 preceding Theorem 3.3, p. 14](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
