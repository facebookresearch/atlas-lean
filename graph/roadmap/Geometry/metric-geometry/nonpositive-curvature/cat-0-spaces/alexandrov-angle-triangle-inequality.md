# Triangle inequality for Alexandrov angles

**Lemma (Poulsen, Proposition 2.1.7).** Let $X$ be a metric space, and let $\gamma_i:[0,L_i]\to X$ for $i=1,2,3$ be geodesic segments parametrized by arclength with $L_i>0$ and common starting point $p$. For positive $s\le L_i$ and $t\le L_j$, let $\beta_{ij}(s,t)$ be the Euclidean comparison angle at $p$ for the points $p,\gamma_i(s),\gamma_j(t)$. Write $\theta_{ij}=\limsup_{s,t\to 0^+}\beta_{ij}(s,t)$ for the Alexandrov angle, with the two arclengths tending to zero independently. Then

$$
\theta_{12}\le \theta_{13}+\theta_{23}.
$$

## Proof

Suppose $\theta_{12}>\theta_{13}+\theta_{23}+3\eta$ for some $\eta>0$. Choose $\varepsilon>0$ smaller than all three segment lengths so that, for both arclengths in $(0,\varepsilon)$, each of $\beta_{13}$ and $\beta_{23}$ is less than its corresponding $\theta_{ij}+\eta$. Choose $s,t$ in that interval and an angle $\alpha$ with $\theta_{13}+\theta_{23}+2\eta<\alpha<\beta_{12}(s,t)$.

Draw a Euclidean triangle with vertex $O$, adjacent vertices $U,V$ at distances $s,t$ from $O$, and angle $\alpha$ at $O$. Choose a ray from $O$ that cuts this angle into angles greater than $\theta_{13}+\eta$ on the $U$ side and $\theta_{23}+\eta$ on the $V$ side. Let $W$ be its intersection with $[U,V]$. Its distance $r$ from $O$ is positive and less than $\varepsilon$, since $W$ lies on the segment between $U$ and $V$.

At fixed adjacent lengths the cosine law makes the opposite side strictly increasing in the included angle. Thus $d(\gamma_1(s),\gamma_3(r))<|UW|$ and $d(\gamma_2(t),\gamma_3(r))<|VW|$, while $d(\gamma_1(s),\gamma_2(t))>|UV|$. Since $|UW|+|WV|=|UV|$, these inequalities contradict the metric triangle inequality.

## Depends on

- [Distance-realising segments](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [The finite comparison angle](../../alexandrov-curvature-bounds/four-point-comparison/comparison-angle.md), at curvature zero.

## Sources

- S. R. B. Poulsen, [*A gentle introduction to CAT(0) spaces*](https://arxiv.org/pdf/2406.09883v1), v1, §2.1, Definition 2.1.3 (printed p. 10, PDF p. 11) and Proposition 2.1.7 (printed pp. 11–12, PDF pp. 12–13).
