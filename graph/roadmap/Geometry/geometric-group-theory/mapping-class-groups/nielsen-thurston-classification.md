# Nielsen–Thurston classification of surface homeomorphisms

Every mapping class $f \in \mathrm{Mod}(S)$ of a finite-type orientable surface $S$ with $\chi(S) < 0$ is periodic (finite order), reducible (preserves a nonempty multicurve), or pseudo-Anosov (stretches and contracts a transverse pair of singular measured foliations by $\lambda > 1$ and $\lambda^{-1}$), with pseudo-Anosov disjoint from the first two types.

**Theorem (Nielsen–Thurston Classification — Thurston, 1988; Farb–Margalit, Theorem 13.2).** Let $S = S_{g, n}$ be a connected orientable surface of finite type with $\chi(S) = 2 - 2g - n < 0$, and let $f \in \mathrm{Mod}(S)$. Then $f$ belongs to at least one of the following three types (with type (3) strictly disjoint from types (1) and (2)):

1. **Periodic:** $f$ has finite order in $\mathrm{Mod}(S)$ (realized by a finite-order isometry for some hyperbolic metric on $S$, by Nielsen realization).
2. **Reducible:** $f$ preserves the isotopy class of a nonempty finite collection $C = \{\alpha_1, \dots, \alpha_k\}$ of pairwise disjoint essential simple closed curves on $S$ (allowing $S$ to be cut along $C$ into simpler subsurfaces on which a power of $f$ restricts).
3. **Pseudo-Anosov:** $f$ is neither periodic nor reducible, and admits a representative homeomorphism $\phi \in f$, a unique **stretch factor (dilatation)** $\lambda > 1$, and a transverse pair of singular measured foliations $(\mathcal{F}^u, \mu_u)$ and $(\mathcal{F}^s, \mu_s)$ on $S$ such that

    $$
    \phi(\mathcal{F}^u, \mu_u) = (\mathcal{F}^u, \lambda \mu_u),
    \qquad
    \phi(\mathcal{F}^s, \mu_s) = (\mathcal{F}^s, \lambda^{-1} \mu_s).
    $$

For the torus $T^2$ ($\chi = 0$), the same trichotomy corresponds to periodic/elliptic ($|\operatorname{tr}(A)| < 2$ or $A = \pm I$), reducible/parabolic ($|\operatorname{tr}(A)| = 2$ with $A \ne \pm I$), and hyperbolic/Anosov ($|\operatorname{tr}(A)| > 2$) matrices in $\mathrm{SL}_2(\mathbb{Z})$.

## Expansion

Decompose Thurston's compactification proof into four major pillars:

1. **Teichmüller space $\mathcal{T}(S)$ and Fenchel–Nielsen coordinates**: parametrizing marked hyperbolic structures on $S_{g, n}$ as $\mathbb{R}^{6g - 6 + 2n}$ with a proper action of $\mathrm{Mod}(S)$.
2. **Projective measured foliations $\mathcal{PMF}(S)$ and Thurston's compactification**: constructing the compactification $\overline{\mathcal{T}(S)} = \mathcal{T}(S) \cup \mathcal{PMF}(S)$ (homeomorphic to the closed ball $\overline{B}^{6g - 6 + 2n}$) on which $\mathrm{Mod}(S)$ acts continuously.
3. **Brouwer fixed-point trichotomy**: every $f \in \mathrm{Mod}(S)$ fixes a point in $\overline{\mathcal{T}(S)}$; an interior fixed point in $\mathcal{T}(S)$ yields a periodic class, a boundary fixed foliation with closed leaves yields a reducible class, and a uniquely ergodic filling boundary fixed foliation yields a pseudo-Anosov pair $(\mathcal{F}^u, \mathcal{F}^s)$.
4. **Uniqueness and algebraic properties**: uniqueness of the stretch factor $\lambda > 1$ (an algebraic unit), exponential growth of curve lengths $i(f^k(\alpha), \beta) \sim c \lambda^k$, and the canonical Birman–Lubotzky–McCarthy reduction system for reducible mapping classes.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Dehn twist about a simple closed curve](dehn-twist.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Proof depends on

- [Mapping class group of the torus is SL_2(Z)](mapping-class-group-of-torus.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Sources

- William P. Thurston, *On the geometry and dynamics of diffeomorphisms of surfaces*, Bulletin of the American Mathematical Society (N.S.) 19 (1988), 417–431, [DOI 10.1090/S0273-0979-1988-15685-6](https://doi.org/10.1090/S0273-0979-1988-15685-6), Theorem 4.
- Albert Fathi, François Laudenbach, and Valentin Poénaru, *Thurston's Work on Surfaces*, Mathematical Notes 48, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/paperback/9780691147352/thurstons-work-on-surfaces).
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 13, Theorem 13.2.
