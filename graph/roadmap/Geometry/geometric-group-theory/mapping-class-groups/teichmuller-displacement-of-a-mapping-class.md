# Teichmüller displacement of a mapping class

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no boundary and $2-2g-n<0$. Write $\mathcal T(S)$ for the space of marked complete finite-area hyperbolic surfaces $(X,m)$, with $m:S\to X$ an orientation-preserving diffeomorphism. Two markings $m_i:S\to X_i$ give the same point if there is an isometry $a:X_1\to X_2$ with $a\circ m_1$ homotopic to $m_2$.

Use the Teichmüller distance $d_T$, one half the logarithm of the least quasiconformal dilatation in the homotopy class of the change of marking $m_2\circ m_1^{-1}$. For $f\in\mathrm{Mod}(S)$ represented by a diffeomorphism $F$, write $fX$ for the point with marking $m\circ F^{-1}$, suppressing the marking in the notation for $X$.

The displacement function and translation length of $f$ are respectively

$$
D_f(X)=d_T(X,fX),\qquad \tau(f)=\inf_{X\in\mathcal T(S)} D_f(X).
$$

The elliptic case means an attained infimum of zero, the hyperbolic case an attained positive infimum, and the parabolic case an unattained infimum, with no requirement that it vanish.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Surfaces carrying a hyperbolic metric](../../differential-geometry/differentiable-manifolds/finsler-metrics/carries-hyperbolic-metric.md)
- [Diffeomorphism of class C^n](../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Homotopy of continuous maps](../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Expansion

- Construct the space of markings and the action on their equivalence classes. Set up dilatation in conformal charts and establish the extremal characterization of the metric, including the punctured case.
- Separate the isometry property of the action from the question whether the displacement attains its infimum.

## Sources

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, §10.1, pp. 275–277; Theorems 11.8–11.9, p. 338, and §11.8, pp. 353–354, for the closed-surface metric; §12.1, pp. 360–361, and §§13.6–13.6.1, pp. 404–405, for the action and displacement cases on $S_{g,n}$.
