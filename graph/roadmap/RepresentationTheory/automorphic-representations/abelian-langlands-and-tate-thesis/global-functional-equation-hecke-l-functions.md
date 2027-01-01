# Global functional equation and meromorphic continuation of Hecke L-functions

By splitting the global Tate zeta integral at adelic norm $1$ and applying adelic Poisson summation, the completed Hecke $L$-function $\Lambda(s, \chi)$ extends meromorphically to $\mathbb{C}$ with functional equation $\Lambda(s, \chi) = \varepsilon(s, \chi)\,\Lambda(1 - s, \chi^{-1})$.

Let $K$ be a number field, $\psi = \prod_v \psi_v$ a nontrivial continuous additive character of $\mathbb{A}_K$ trivial on $K$, and $dx = \prod_v dx_v$ the self-dual Haar measure on $\mathbb{A}_K$ (so $\mathrm{vol}(\mathbb{A}_K / K) = 1$). Let $\chi \colon \mathbb{A}_K^\times / K^\times \to \mathbb{C}^\times$ be a continuous idele class quasicharacter, and write $\mathbb{A}_K^1 = \{x \in \mathbb{A}_K^\times : |x|_{\mathbb{A}} = 1\}$ for the norm-one ideles, whose quotient $K^\times \backslash \mathbb{A}_K^1$ is compact of positive finite volume $V_K$.

**Theorem (Tate's global theorem for Hecke $L$-functions).**

1. For every $f \in \mathcal{S}(\mathbb{A}_K)$, the global zeta integral $Z(f, \chi, s)$ admits a meromorphic continuation to all $s \in \mathbb{C}$ given by the Riemann–Tate decomposition

    $$Z(f, \chi, s) = Z_{\ge 1}(f, \chi, s) + Z_{\ge 1}(\hat{f}, \chi^{-1}, 1 - s) + \delta(\chi)\left(\frac{\hat{f}(0)}{s - 1 + s_\chi} - \frac{f(0)}{s + s_\chi}\right),$$

    where the truncated integral $Z_{\ge 1}(f, \chi, s)$ over $|x|_{\mathbb{A}} \ge 1$ is entire, and $\delta(\chi) = V_K$ if $\chi|_{\mathbb{A}_K^1} = 1$ (so $\chi = |\cdot|_{\mathbb{A}}^{s_\chi}$ for a unique $s_\chi \in \mathbb{C}$) and $\delta(\chi) = 0$ otherwise.
2. For all $f \in \mathcal{S}(\mathbb{A}_K)$ and all $s \in \mathbb{C}$, the global zeta integral satisfies the symmetry

    $$Z(f, \chi, s) = Z(\hat{f}, \chi^{-1}, 1 - s).$$

3. Consequently, the completed Hecke $L$-function $\Lambda(s, \chi) = \prod_v L_v(s, \chi_v)$, whose archimedean factors $L_v$ are those of the [completed Hecke $L$-function](../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md) (for $\chi = \chi_0\lvert\cdot\rvert^{\sigma(\chi)}$ with $\chi_0$ unitary, $L_v(s, \chi_v)$ means $L_v(s + \sigma(\chi), \chi_{0,v})$), extends meromorphically to $\mathbb{C}$; it is entire whenever $\chi|_{\mathbb{A}_K^1} \ne 1$, and when $\chi = |\cdot|_{\mathbb{A}}^{s_\chi}$ ($s_\chi \in \mathbb{C}$) it is holomorphic on $\mathbb{C} \setminus \{-s_\chi, 1 - s_\chi\}$ with simple poles at $s = -s_\chi$ and $s = 1 - s_\chi$. It satisfies the global functional equation

    $$\Lambda(s, \chi) = \varepsilon(s, \chi)\,\Lambda(1 - s, \chi^{-1}), \qquad \varepsilon(s, \chi) = \prod_v \varepsilon(s, \chi_v, \psi_v),$$

    where almost all factors in the product are $1$ and the global root number $\varepsilon(s, \chi)$ is independent of the choice of $\psi$.

Boundary conditions: the compactness of $K^\times \backslash \mathbb{A}_K^1$ guarantees finiteness of $V_K$ and vanishing of $\int_{K^\times \backslash \mathbb{A}_K^1} \chi(y)\,dy$ for nontrivial $\chi|_{\mathbb{A}_K^1}$; the product $\prod_v \varepsilon(s, \chi_v, \psi_v)$ is finite because $c(\psi_v) = 0$ and $\chi_v$ is unramified at almost all finite places $v$.

## Depends on

- [Global Tate zeta integral and Euler product factorization](global-tate-zeta-integral-and-euler-product.md), for the global zeta integral and Euler product
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for the local $L$- and $\varepsilon$-factors
- [Self-duality of the adele ring](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adele-self-duality.md), for the additive pairing.
- [The dual of the additive adele quotient](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/dual-of-adele-quotient.md), for the possible characters.
- [Volume of the additive adele quotient](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/volume-of-adele-quotient.md), for the standard normalization.
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-poisson-summation.md), for the adelic Poisson summation formula
- [Meromorphic continuation of Hecke L-functions](../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md), for the archimedean factors $L_\infty$ (built from $\Gamma_{\mathbb{R}}$ and $\Gamma_{\mathbb{C}}$) of the completed Hecke $L$-function
- [Normalization of Tate's local $L$- and $\varepsilon$-factors](../../../NumberTheory/zeta-l-functions/normalization-of-tate-local-factors.md), for the archimedean local factors $\varepsilon(s, \chi_v, \psi_v)$

## Proof depends on

- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-poisson-summation.md), for transforming the $\lvert x \rvert_{\mathbb{A}} \le 1$ integral into a sum over $K^\times$ of $\hat{f}$ plus the boundary terms at $0$
- [Local Fourier inversion](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/local-fourier-inversion.md), for the standard self-dual factors of $dx$.
- [The product formula](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/adelic-norm-principal-embedding.md), for cancellation of the local measure changes on scaling the standard character by $a\in K^\times$.
- [Volume of the additive adele quotient](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/volume-of-adele-quotient.md), for $\mathrm{vol}(\mathbb{A}_K/K)=1$.
- [Global Tate zeta integral and Euler product factorization](global-tate-zeta-integral-and-euler-product.md), for factoring $Z(f, \chi, s)$ and $Z(\hat{f}, \chi^{-1}, 1-s)$
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for dividing out local ratios $Z_v/L_v$ to deduce $\Lambda(s, \chi) = \varepsilon(s, \chi)\Lambda(1-s, \chi^{-1})$
- [Unramified local Tate zeta computation](unramified-local-tate-zeta-computation.md), for $\varepsilon(s, \chi_v, \psi_v) = 1$ at almost all finite places
- [Tate's local functional equation](../../../NumberTheory/zeta-l-functions/tate-equation-with-arbitrary-additive-haar-measure.md), for the archimedean local functional equation divided out in the proof

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions", in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, §4.4, Theorem 4.4.1 and Corollary.
- D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in Mathematics 186, Springer, 1999, §7.2, Theorem 7-11 and Corollary 7-12 ([DOI](https://doi.org/10.1007/978-1-4757-3085-2)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.1 (Tate's thesis, global functional equation) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
