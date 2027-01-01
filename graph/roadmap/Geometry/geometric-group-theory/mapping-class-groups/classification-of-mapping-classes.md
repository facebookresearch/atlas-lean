# Nielsen–Thurston classification of surface homeomorphisms

Every mapping class $f \in \mathrm{Mod}(S)$ of a finite-type orientable surface $S$ with $\chi(S) < 0$ is periodic (finite order), reducible (preserves a nonempty multicurve), or pseudo-Anosov (stretches and contracts a transverse pair of singular measured foliations by $\lambda > 1$ and $\lambda^{-1}$), with pseudo-Anosov disjoint from the first two types.

**Theorem (Nielsen–Thurston Classification, Farb–Margalit, version 5.0, Theorem 13.2).** Let $S = S_{g, n}$ be a connected orientable surface of finite type with $\chi(S) = 2 - 2g - n < 0$, and let $f \in \mathrm{Mod}(S)$. Then $f$ belongs to at least one of the following three types (with type (3) strictly disjoint from types (1) and (2)):

1. **Periodic:** $f$ has finite order in $\mathrm{Mod}(S)$ (realized by a finite-order isometry for some hyperbolic metric on $S$, by Nielsen realization).
2. **Reducible:** $f$ preserves the isotopy class of a nonempty finite collection $C = \{\alpha_1, \dots, \alpha_k\}$ of pairwise disjoint essential simple closed curves on $S$ (allowing $S$ to be cut along $C$ into simpler subsurfaces on which a power of $f$ restricts).
3. **Pseudo-Anosov:** $f$ is neither periodic nor reducible, and admits a representative homeomorphism $\phi \in f$, a unique **stretch factor (dilatation)** $\lambda > 1$, and a transverse pair of singular measured foliations $(\mathcal{F}^u, \mu_u)$ and $(\mathcal{F}^s, \mu_s)$ on $S$ such that

    $$
    \phi(\mathcal{F}^u, \mu_u) = (\mathcal{F}^u, \lambda \mu_u),
    \qquad
    \phi(\mathcal{F}^s, \mu_s) = (\mathcal{F}^s, \lambda^{-1} \mu_s).
    $$

For the torus $T^2$ ($\chi = 0$), the same trichotomy corresponds to periodic/elliptic ($|\operatorname{tr}(A)| < 2$ or $A = \pm I$), reducible/parabolic ($|\operatorname{tr}(A)| = 2$ with $A \ne \pm I$), and hyperbolic/Anosov ($|\operatorname{tr}(A)| > 2$) matrices in $\mathrm{SL}_2(\mathbb{Z})$.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Surfaces carrying a hyperbolic metric](../../differential-geometry/differentiable-manifolds/finsler-metrics/carries-hyperbolic-metric.md)
- [Mapping class group of the torus is SL_2(Z)](mapping-class-group-of-torus.md)

## Proof depends on

- [Teichmüller displacement of a mapping class](teichmuller-displacement-of-a-mapping-class.md)
- [A reduction system from short curve iterates](reduction-by-short-curve-iterates.md)
- [Translation along a line through a displacement minimizer](translation-along-a-line-through-a-displacement-minimizer.md)
- [Dehn twist about a simple closed curve](dehn-twist.md)
- [Brouwer's fixed-point theorem for the standard simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)

## Expansion

- For the displacement proof, handle the fixed-point case by the finite stabilizer of a marked surface. Treat realization of periodic classes as a separate direction. For an unattained infimum use a reduction system from a short curve orbit.
- For a positive attained minimum, pass from the invariant line to the horizontal and vertical measured foliations of a quadratic differential. Check their scaling, uniqueness of the stretch factor and incompatibility with periodic and reducible classes. Deal separately with the trace test on the torus, taking the two central matrices in the periodic case.
- For the compactification route, construct Fenchel–Nielsen coordinates, the projective measured foliation boundary and the continuous action on the closed ball. Apply the fixed-point theorem and distinguish the possible invariant foliations without assuming unique ergodicity from projective invariance alone.
- Separate further questions on algebraicity of the stretch factor, intersection growth for essential curves and canonical reduction systems.

## Sources

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, Theorem 7.1, p. 211; §§13.1–13.3, pp. 387–398, especially Theorem 13.2 on p. 397; §13.6, pp. 404–411, for the proof by displacement and the comparison with compactification.
- William P. Thurston, [*On the geometry and dynamics of diffeomorphisms of surfaces*](https://doi.org/10.1090/S0273-0979-1988-15685-6), Bull. Amer. Math. Soc. (N.S.) 19 (1988), pp. 417–431, Theorem 4 (not read; unverified).
- Albert Fathi, François Laudenbach and Valentin Poénaru, [*Thurston’s Work on Surfaces*](https://press.princeton.edu/books/paperback/9780691147352/thurstons-work-on-surfaces), Mathematical Notes 48, Princeton University Press (2012) (not read; unverified).
- Benson Farb and Dan Margalit, [*A Primer on Mapping Class Groups*](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Princeton Mathematical Series 49, Princeton University Press (2012), Chapter 13, Theorem 13.2 (not read; unverified).
