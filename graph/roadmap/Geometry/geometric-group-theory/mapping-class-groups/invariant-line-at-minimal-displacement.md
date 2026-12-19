# An invariant Teichmüller line at a positive displacement minimum

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no boundary and $2-2g-n<0$. Let $f\in\mathrm{Mod}(S)$ act by change of marking on Teichmüller space $\mathcal T(S)$ with its Teichmüller metric $d_T$. Write $D_f(X)=d_T(X,fX)$ and $\tau(f)=\inf_X D_f(X)$.

Suppose $D_f(X)=\tau(f)>0$. The unique complete Teichmüller geodesic through $X$ and $fX$ is invariant under $f$. In the unit-speed parametrization $\gamma:\mathbb R\to\mathcal T(S)$ with $\gamma(0)=X$ and $\gamma(\tau(f))=fX$, the action on the line is

$$
f\gamma(t)=\gamma(t+\tau(f))\qquad(t\in\mathbb R).
$$

Here a complete geodesic line is an isometric copy of the entire real line.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Teichmüller displacement of a mapping class](teichmuller-displacement-of-a-mapping-class.md)
- [Geodesics defined for all times](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic.md)

## Proof depends on

- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Expansion

- Establish unique continuation of the Teichmüller segment joining the two marked points to a complete line.
- At an interior point of the segment compare displacement with the minimum. Analyze equality in the triangle inequality and use the common subsegment to identify the two lines. Track the direction and distance of translation.

## Sources

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, §13.6.4, introduction and Step 1, pp. 407–408, and the distance equality on p. 409. See also Proposition 11.18 and Theorem 11.19, p. 355, for closed surfaces.
