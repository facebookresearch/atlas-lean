# Alexandrov’s lemma for a point on a side

**Lemma (Poulsen, Lemma 2.1.8).** Let $A,B,C,P$ be distinct points in a geodesic metric space, with $P$ on a geodesic segment from $B$ to $C$. Write $\widetilde{\angle}_X(Y,Z)$ for the angle at the vertex corresponding to $X$ in the Euclidean comparison triangle for $X,Y,Z$. The following two quantities have the same sign, including when they vanish:

$$
\widetilde{\angle}_B(A,C)-\widetilde{\angle}_B(A,P),
\qquad
\widetilde{\angle}_P(A,B)+\widetilde{\angle}_P(A,C)-\pi.
$$

## Proof

In a Euclidean comparison triangle $\bar A\bar B\bar P$ for $ABP$, extend the ray from $\bar B$ through $\bar P$ to a point $C^*$ at distance $d(B,C)$ from $\bar B$. Then $|\bar P C^*|=d(P,C)$. At $\bar B$ the angle toward $C^*$ is the same as the angle toward $\bar P$, with the other leg directed toward $\bar A$. Comparing with the triangle for $ABC$, the cosine law shows that the first quantity has the sign of $d(A,C)-|\bar A C^*|$.

At $\bar P$ the rays toward $\bar B$ and $C^*$ are opposite. The angle between the rays toward $\bar A$ and $C^*$ is therefore $\pi-\widetilde{\angle}_P(A,B)$. Comparing with the triangle for $APC$ now shows, again by the cosine law at fixed adjacent lengths, that the second quantity has the sign of the same distance difference.

## Depends on

- [Distance-realising segments](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [The finite comparison angle](../../alexandrov-curvature-bounds/four-point-comparison/comparison-angle.md), at curvature zero.

## Sources

- S. R. B. Poulsen, [*A gentle introduction to CAT(0) spaces*](https://arxiv.org/pdf/2406.09883v1), v1, §2.1, Lemma 2.1.8 (printed p. 12, PDF p. 13).
