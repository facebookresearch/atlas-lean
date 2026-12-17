# Total signed curvature of a cyclic chain of smooth arcs

In the oriented Euclidean plane, let $\gamma_1,\ldots,\gamma_m$ be a list of $m\ge 1$ smooth parametrized arcs on closed intervals of positive length, each with nonzero velocity up to both endpoints. Traverse each arc in the direction of increasing parameter. Use cyclic indexing, so $\gamma_{m+1}=\gamma_1$, and suppose the end of each $\gamma_i$ is the start of $\gamma_{i+1}$. Let $T_i^-$ be the forward unit tangent at the end of $\gamma_i$ and $T_i^+$ the forward unit tangent at the start of $\gamma_{i+1}$, obtained by normalizing the respective endpoint velocities. Suppose $T_i^+\ne -T_i^-$ for every $1\le i\le m$. Write $j_i$ for the unique angle in $(-\pi,\pi)$ rotating $T_i^-$ to $T_i^+$, with positive angles turning counterclockwise. If $B_i$ is the signed bending of $\gamma_i$, the total signed curvature of this traversal is the real number $\sum_{i=1}^m(B_i+j_i)$. The term $j_m$ counts the joint from the last arc back to the first.

## Depends on

- [Euclidean plane for the Umlaufsatz](plane.md)
- [Velocity of a plane curve](velocity.md)
- [Signed bending at arbitrary speed](bending-at-arbitrary-speed.md)

## Proof depends on

None.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry? Curves and surfaces, arXiv lecture notes (2025), arXiv:2012.11814v7, §6C, p. 57.
