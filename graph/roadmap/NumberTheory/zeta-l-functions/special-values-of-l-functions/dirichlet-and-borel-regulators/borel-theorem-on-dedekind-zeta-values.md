# Borel's theorem on special values of Dedekind zeta functions

For every number field $K$ and every integer $n \ge 2$, the Borel regulator maps $K_{2n-1}(\mathcal{O}_K)$ onto a full lattice of rank $d_n = \operatorname{ord}_{s=1-n}\zeta_K(s)$ with finite kernel, and the leading Taylor coefficient $\zeta_K^*(1 - n)$ equals $R_n(K)$ up to a nonzero rational factor.

**Theorem (Borel, 1974/1977).** Let $K$ be a number field of degree $d = r_1 + 2r_2$ and discriminant $D_K$, let $n \ge 2$ be an integer, and let $d_n = r_2$ if $n$ is even and $d_n = r_1 + r_2$ if $n$ is odd. Then:

1. (**Rank and full lattice**) $K_{2n-1}(\mathcal{O}_K)$ is finitely generated of rank $d_n$ while $K_{2n-2}(\mathcal{O}_K)$ is finite (Quillen finite generation and Borel's rank theorem), and the Borel regulator map $r_n^{\mathrm{Bo}} \colon K_{2n-1}(\mathcal{O}_K) \to \mathbb{R}(n - 1)^\Sigma_+$ has kernel $K_{2n-1}(\mathcal{O}_K)_{\mathrm{tors}}$ and full-lattice image of covolume $R_n(K) > 0$;
2. (**Order of vanishing**) the Dedekind zeta function $\zeta_K(s)$ vanishes at $s = 1 - n$ to exact order $d_n$;
3. (**Rationality of the leading term**) the leading Taylor coefficient $\zeta_K^*(1 - n) = \lim_{s \to 1 - n} (s - (1 - n))^{-d_n}\,\zeta_K(s)$ satisfies

$$
\frac{\zeta_K^*(1 - n)}{R_n(K)} \in \mathbb{Q}^\times;
$$

equivalently, via the functional equation of $\zeta_K(s)$ (where the archimedean Gamma factors contribute $\pi^{n d - d_n} |D_K|^{1/2}$ modulo $\mathbb{Q}^\times$),

$$
\frac{\zeta_K(n)}{\pi^{n d - d_n}\,|D_K|^{1/2}\,R_n(K)} \in \mathbb{Q}^\times.
$$

## Expansion

This is an umbrella theorem bridging algebraic $K$-theory, continuous cohomology of arithmetic groups, and Tamagawa numbers. A full expansion into elementary formalizable leaves requires:

- Quillen's finite generation of $K_m(\mathcal{O}_K)$ for all $m \ge 0$;
- Borel's stability theorem for $H^*(\mathrm{SL}_N(\mathcal{O}_K), \mathbb{R})$ in low degrees and comparison with relative Lie-algebra cohomology $H^*_{\mathrm{cont}}(\mathrm{SL}_N(K \otimes \mathbb{R}), \mathbb{R})$;
- Tamagawa number $\tau(\mathrm{SL}_N) = 1$ and the volume computation of $\mathrm{SL}_N(\mathcal{O}_K) \backslash \mathrm{SL}_N(K \otimes \mathbb{R}) / K_\infty$ in terms of $\prod_{m=2}^N \zeta_K(m)$ (Weil/Siegel/Borel);
- extraction of the single-factor ratio $\zeta_K^*(1 - n) / R_n(K) \in \mathbb{Q}^\times$ via the functional equation of $\zeta_K(s)$.

## Depends on

- [Borel regulator map and higher regulators](borel-regulator-map.md)
- [Leading term of the Dedekind zeta function at s = 0](dedekind-zeta-leading-term-at-zero.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Proof depends on

- [Borel regulator map and higher regulators](borel-regulator-map.md)
- [Analytic class-number formula at s = 1](analytic-class-number-formula-at-one.md)
- [Leading term of the Dedekind zeta function at s = 0](dedekind-zeta-leading-term-at-zero.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)
- [Siegel sets and reduction theory for adelic groups](../../../algebraic-number-theory/adeles-class-field-theory/reduction-theory-for-adelic-groups.md)

## Sources

- Armand Borel, *Stable real cohomology of arithmetic groups*, Annales Scientifiques de l'École Normale Supérieure (4) 7 (1974), no. 2, 235–272, <https://doi.org/10.24033/asens.1269>.
- Armand Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zêta aux points entiers*, Annali della Scuola Normale Superiore di Pisa, Classe di Scienze (4) 4 (1977), no. 4, 613–636, Theorem 6.2, <http://www.numdam.org/item/ASNSP_1977_4_4_4_613_0/>.
- José Ignacio Burgos Gil, *The Regulators of Beilinson and Borel*, CRM Monograph Series 15, American Mathematical Society, 2002, Theorem 1.13, <https://doi.org/10.1090/crmm/015>.
