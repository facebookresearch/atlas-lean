# Stability of the infinity-category of spectra

The $\infty$-category of spectra $\mathrm{Sp}$ is a stable presentable $\infty$-category: it has a zero object, admits all small limits and colimits, its suspension and loop functors $\Sigma \dashv \Omega$ are mutually inverse equivalences, and a square in $\mathrm{Sp}$ is a pushout (cofiber) square if and only if it is a pullback (fiber) square.

Let $\mathrm{Sp}$ be the $\infty$-category of spectra (equivalently the stabilization $\operatorname{Stab}(\mathcal{S}_*) \simeq \lim(\cdots \xrightarrow{\Omega} \mathcal{S}_* \xrightarrow{\Omega} \mathcal{S}_*)$ of pointed spaces, or the $\infty$-categorical localization of symmetric spectra at stable weak equivalences). Then:

1. $\mathrm{Sp}$ is pointed (the initial and terminal objects coincide in a zero spectrum $0$) and admits all small limits and colimits.
2. Every morphism $f \colon X \to Y$ in $\mathrm{Sp}$ fits into both a fiber sequence $\operatorname{fib}(f) \to X \xrightarrow{f} Y$ and a cofiber sequence $X \xrightarrow{f} Y \to \operatorname{cofib}(f)$, and a square in $\mathrm{Sp}$ is a pushout square if and only if it is a pullback square. In particular, every cofiber sequence is a fiber sequence and conversely, with canonical equivalence $\operatorname{cofib}(f) \simeq \Sigma \operatorname{fib}(f)$.
3. The suspension and loop functors

$$
\Sigma \colon \mathrm{Sp} \rightleftarrows \mathrm{Sp} \colon \Omega
$$

are inverse equivalences of $\infty$-categories.
4. For every presentable stable $\infty$-category $\mathcal{D}$, precomposition with $\Sigma^\infty_+ \colon \mathcal{S} \to \mathrm{Sp}$ induces an equivalence $\operatorname{Fun}^L(\mathrm{Sp}, \mathcal{D}) \xrightarrow{\sim} \mathcal{D}$ given by evaluation at the sphere spectrum $\mathbb{S}$.

## Expansion

The free-symmetric-spectrum calculation identifies the adjoints of the structure maps as precomposition in pointed simplicial mapping objects. The comparison of reduced excisive functors, $\Omega$-spectra, and localized symmetric spectra remains to be established. The proof also needs the stability criterion relating pushouts, pullbacks, suspension, and loops; presentability and exactness of filtered colimits; and the universal property given by evaluation at the sphere spectrum.

## Depends on

- [The category of spectra](../spectra.md)
- [Suspension spectra](../suspension-spectra.md)
- [Sequential and symmetric models of spectra](../sequential-spectrum-comparison.md)

## Proof depends on

- [The category of spectra](../spectra.md)
- [Suspension spectra](../suspension-spectra.md)
- [Stable exactness and long exact sequences](../../../homotopical-algebra/model-category-development/stable-exactness.md)
- [Adjoint structure maps via free symmetric spectra](adjoint-structure-maps-free-symmetric-spectra.md)

## Sources

- M. Groth, [“A short course on $\infty$-categories”](https://doi.org/10.1201/9781351251624), in *Handbook of Homotopy Theory* (ed. H. Miller), CRC Press, 2020, Section 5.
- D. Gepner, [“An introduction to higher categorical algebra”](https://doi.org/10.1201/9781351251624), in *Handbook of Homotopy Theory* (ed. H. Miller), CRC Press, 2020.
- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.1.9, Corollary 1.4.2.27, Proposition 1.4.3.6, and Corollary 1.4.4.6.
- M. Hovey, B. Shipley, and J. Smith, [“Symmetric spectra”](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, Section 3.
