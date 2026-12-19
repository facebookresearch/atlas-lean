# FSZ denominators of the linear-form coefficients

This page is about the denominators of the rational coefficients in the Fischler–Sprang–Zudilin linear forms in Hurwitz zeta values. It asks which powers of the least common multiple of the first $n$ (or $n+1$) integers clear those denominators.

Let $s$ and $D$ be positive integers with $s$ odd and $s \ge 3D$, and let $n \ge 1$ be an integer such that $Dn$ is even. Define the rational function

$$
R_n(t) = D^{3Dn}\, n!^{s + 1 - 3D}\, \frac{\prod_{j=0}^{3Dn} \bigl(t - n + \frac{j}{D}\bigr)}{\prod_{j=0}^{n} (t + j)^{s+1}}
$$

and write its partial fraction expansion as $R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} / (t + k)^i$ with rational $a_{i,k}$. Following the source, define the coefficients

$$
\rho_i = \sum_{k=0}^{n} a_{i,k} \quad (3 \le i \le s,\ i \text{ odd}),
\qquad
\rho_{0,j} = -\sum_{k=0}^{n} \sum_{\ell=0}^{k} \sum_{i=1}^{s} \frac{a_{i,k}}{(\ell + \frac{j}{D})^i} \quad (1 \le j \le D).
$$

These are the coefficients of the linear forms in [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md). Let $d_n = \operatorname{lcm}\{1, \dots, n\}$.

**Lemma.** We have

$$
d_n^{s + 1 - i} \rho_i \in \mathbb{Z} \quad (i = 3, 5, \dots, s)
\qquad\text{and}\qquad
d_{n+1}^{s + 1} \rho_{0,j} \in \mathbb{Z} \quad (j = 1, \dots, D).
$$

## Depends on

- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)

## Proof depends on

- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)

## Proof route

Factor $R_n(t) = (t - n) G(t)^{s+1-3D} \prod_{\ell=0}^{3D-1} F_{-n + \ell n/D}(t)$ into building blocks that each have simple poles with integer residues. This proves $d_n^{s+1-i} a_{i,k} \in \mathbb{Z}$. For $1 \le j \le D - 1$, $R_n(\ell_0 - k_0 + j/D)$ vanishes at every $0 \le \ell_0 \le k_0 \le n$. So if any inner sum in $d_{n+1}^{s+1} \rho_{0,j}$ had negative $p$-adic valuation, then $v_p(k_0 - k_1) > v_p(d_{n+1})$. That is impossible, since $0 < |k_0 - k_1| \le n$.

## Sources

- S. Fischler, J. Sprang, and W. Zudilin, [*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X), *Compositio Mathematica* 155 (2019), no. 5, pp. 938–952 ([arXiv:1803.08905v2](https://arxiv.org/abs/1803.08905v2)), Lemma 3.1.
