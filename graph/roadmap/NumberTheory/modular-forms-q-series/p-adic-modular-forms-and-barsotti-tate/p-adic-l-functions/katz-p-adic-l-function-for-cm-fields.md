# Katz's p-adic L-function for CM fields

For a CM field $K$ and a prime $p$ whose primes above $p$ in the maximal totally real subfield $F$ all split in $K$, Katz constructed a multivariable $p$-adic $L$-function (via $p$-adic Eisenstein measures on Hilbert modular varieties) interpolating the critical algebraic Hecke $L$-values of algebraic Hecke characters of $K$ divided by CM periods.

**Theorem (Katz, 1978, Theorem 5.3.0 — $p$-adic $L$-function for CM fields).** Let $K$ be a CM field with maximal totally real subfield $F$ of degree $g = [F : \mathbb{Q}]$, let $p$ be a prime satisfying the **ordinary hypothesis** that every prime of $F$ dividing $p$ splits in $K$, and fix a $p$-adic CM type $\Sigma \subset \operatorname{Hom}(K, \overline{\mathbb{Q}})$ (a choice of one prime $\mathfrak{P}$ above each $\mathfrak{p} \mid p$ of $F$, giving a bijection between $\Sigma$ and $\operatorname{Hom}(F, \mathbb{R})$). Let $\mathfrak{c}$ be an integral ideal of $\mathcal{O}_K$ prime to $p$, and let $\mathrm{Gal}(K(\mathfrak{c}p^\infty)/K)$ be the Galois group of the maximal abelian extension of $K$ unramified outside $\mathfrak{c}p$. Then there exists a bounded $\widehat{\mathcal{O}}_{\mathbb{Q}_p^{\mathrm{nr}}}$-valued $p$-adic measure $\mu_{\Sigma, \mathfrak{c}}$ on $\mathrm{Gal}(K(\mathfrak{c}p^\infty)/K)$ such that for every algebraic Hecke character $\lambda$ of $K$ of conductor dividing $\mathfrak{c}p^\infty$ and critical infinity type $-k\Sigma - d(\Sigma - \bar{\Sigma})$ (with $k \ge 1$, $d \in \mathbb{Z}_{\ge 0}^\Sigma$, or $k \le 0$ with $k + d_\sigma \ge 1$), the integral $\mathcal{L}_p(\lambda) = \int \lambda\,d\mu_{\Sigma, \mathfrak{c}}$ satisfies an exact algebraic interpolation formula of the form

$$
\frac{\mathcal{L}_p(\lambda)}{\Omega_p^{k\Sigma + 2d}} = C(\lambda, \Sigma, \mathfrak{c}) \cdot \prod_{\sigma \in \Sigma} \Gamma(k + d_\sigma) \cdot \operatorname{Eul}_p(\lambda, \Sigma) \cdot \frac{L_{\mathfrak{c}}(\lambda, 0)}{\Omega_\infty^{k\Sigma + 2d}},
$$

where $\Omega_\infty \in (\mathbb{C}^\times)^\Sigma$ and $\Omega_p \in (\widehat{\mathcal{O}}_{\mathbb{Q}_p^{\mathrm{nr}}}^\times)^\Sigma$ are the complex and $p$-adic CM periods of a fixed CM abelian variety of type $(K, \Sigma)$, $\operatorname{Eul}_p(\lambda, \Sigma)$ is the modified Euler factor removing the $p$-adic primes according to the $p$-adic CM type $\Sigma$, and $C(\lambda, \Sigma, \mathfrak{c})$ is the explicit archimedean ($\pi^d$, polarization/discriminant) and local Gauss-sum/root-number factor of Katz (Theorem 5.3.0) and Hida–Tilouine (Theorem II).

## Expansion

Katz's construction is the higher-dimensional geometric prototype of $p$-adic $L$-functions constructed from $p$-adic modular forms. Key sub-nodes needed for expansion include:

- Hilbert–Blumenthal modular varieties over $\mathbb{Z}_p$ and Katz's $p$-adic Hilbert modular forms on the ordinary Igusa tower;
- $p$-adic Eisenstein measures on Hilbert modular varieties and the Maass–Shimura differential operators $\theta(\sigma)$ matching real-analytic $C^\infty$ operators at CM points (Katz 1978, Chapters II–IV);
- comparison of complex and $p$-adic CM periods $\Omega_\infty, \Omega_p$ and evaluation of the $p$-adic Eisenstein measure at CM points (Katz 1978, Chapter V, Theorem 5.3.0; Hida–Tilouine 1993).

## Depends on

- [Katz p-adic modular forms and the Igusa tower](../katz-p-adic-modular-forms/katz-p-adic-modular-forms-and-igusa-tower.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)
- [Functional equation of Hecke L-functions](../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Proof depends on

- [Katz p-adic modular forms and the Igusa tower](../katz-p-adic-modular-forms/katz-p-adic-modular-forms-and-igusa-tower.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)
- [Functional equation of Hecke L-functions](../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Sources

- Nicholas M. Katz, *$p$-adic $L$-functions for CM fields*, Inventiones Mathematicae 49 (1978), no. 3, 199–297, Theorem 5.3.0, <https://doi.org/10.1007/BF01390187>.
- Haruzo Hida and Jacques Tilouine, *Anti-cyclotomic Katz $p$-adic $L$-functions and congruence modules*, Annales Scientifiques de l'École Normale Supérieure (4) 26 (1993), no. 2, 189–259, <https://doi.org/10.24033/asens.1671>.
