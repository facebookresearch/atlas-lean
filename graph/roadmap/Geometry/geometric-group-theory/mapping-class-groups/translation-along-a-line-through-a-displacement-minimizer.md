# Translation along a line through a displacement minimizer

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no
boundary and $2-2g-n < 0$. Let $f\in\mathrm{Mod}(S)$ act on the Teichmüller space
$\mathcal T(S)$ by change of marking. For a representative $F$ of $f$, the marking $m$
becomes $m\circ F^{-1}$. Use the Teichmüller distance $d_T$, half the logarithm of the
least quasiconformal dilatation in the change-of-marking class. Put

$$
D_f(Z)=d_T(Z,fZ),\qquad \tau(f)=\inf_{Z\in\mathcal T(S)}D_f(Z).
$$

Suppose $X\in\mathcal T(S)$ attains this infimum and $D_f(X)=\tau(f)>0$.
There is a unique complete Teichmüller geodesic line through $X$ and $fX$. Orient it
from $X$ to $fX$ and parametrize it by $\gamma\colon\mathbb R\to\mathcal T(S)$ with

$$
\gamma(0)=X,\qquad \gamma(\tau(f))=fX,\qquad
d_T(\gamma(s),\gamma(t))=|s-t|\quad(s,t\in\mathbb R).
$$

The mapping class $f$ preserves this line and translates it in the positive direction:

$$
f\gamma(t)=\gamma(t+\tau(f))\qquad(t\in\mathbb R).
$$

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Teichmüller displacement of a mapping class](teichmuller-displacement-of-a-mapping-class.md)
- [Geodesics defined for all times](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic.md) with [exact distance preservation](../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md) for all pairs of times

## Proof depends on

- [Continuation of a marked Teichmüller segment](continuation-of-a-marked-teichmuller-segment.md), using the finite-type extremal theorem including punctures
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) and the distances [from its start](../../metric-geometry/geodesics-in-metric-spaces/dist-left.md) and [to its end](../../metric-geometry/geodesics-in-metric-spaces/dist-right.md)
- [Triangle inequality](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Sources

The translation formula is derived here using the continuation result. The reference is
for the displacement argument.

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, §13.6.4, introduction and Step 1, pp. 407–408, and the distance equality on p. 409 (not read; unverified).
