# Influence in a threshold process

Let $G$ be a directed graph on a finite vertex set $V$ with decidable equality,
let $g$ be a general threshold model, and let $S$ be a seed set. Write $A_\theta(S)$
for the final active set obtained from $S$ with threshold vector $\theta$.
Let $\mu_V$ be the product of uniform measures on $[0,1]$, one for each vertex.
The threshold influence of $S$ is the nonnegative extended-real integral

$$\sigma_g(S)=\int^-_{\mathbb R^V}|A_\theta(S)|\,d\mu_V(\theta).$$

That is, the influence uses the final active count and thresholds that are
independent across vertices.

## Related topics

- [Final active set of a threshold process](threshold-final-active-set.md)
- [Independent uniform coordinates](uniform-coordinates.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §1.1, expected final spread, and §3, the threshold process, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
