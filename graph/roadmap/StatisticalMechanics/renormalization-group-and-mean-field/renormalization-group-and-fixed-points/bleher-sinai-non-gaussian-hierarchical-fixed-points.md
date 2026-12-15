# Bleher–Sinai non-Gaussian solutions of the hierarchical equation

Just below each critical value $c_k = r^{1/(k+1)}$, the main integral equation of hierarchical models has a non-Gaussian solution, bounded by a Gaussian with an extra decay factor $\exp(-A_0 \varepsilon |z|^\alpha)$.

Fix $r$, $g$, $h$ as for the [main integral equation of hierarchical models](hierarchical-main-integral-equation-and-thermodynamic-stability.md), let $c_k = r^{1/(k+1)}$ for $k = 1, 2, \dots$ and, for $c < c_k$, let $\varepsilon = c_k - c$.

**Theorem (Bleher–Sinai, 1975, Theorem 1).** For every $k = 1, 2, \dots$ there is $\delta_k > 0$ such that for every $\varepsilon$ with $0 < \varepsilon \le \delta_k$ there exists a normed solution $f_\varepsilon(z)$ of the main integral equation at $\beta = 1$,

$$
f_\varepsilon(z) = L_\varepsilon \int \cdots \int f_\varepsilon(z_1) \cdots f_\varepsilon(z_r)\, e^{Q(z_1, \dots, z_r)}\, \delta\Bigl(\sum_{i=1}^r z_i - \frac{r z}{\sqrt c}\Bigr) \prod_{i=1}^r dz_i,
$$

with

$$
0 < f_\varepsilon(z) \le 2\sqrt{\frac{a_0}{\pi}}\, \exp\bigl[-\bigl(a_0 z^2 + A_0\, \varepsilon\, |z|^\alpha\bigr)\bigr], \qquad a_0 = \frac{h + g}{r - c},
$$

where $A_0 = A_0(k)$ and $\alpha$ is the root of $c^\alpha = r$. These solutions $f_\varepsilon(z)$ depend continuously on $\varepsilon$ for every fixed $z$.

## Depends on

- [Main integral equation of hierarchical models and thermodynamically stable solutions](hierarchical-main-integral-equation-and-thermodynamic-stability.md)

## Proof depends on

- [Gaussian solution of the hierarchical equation and the spectrum of its linearization](hierarchical-gaussian-fixed-point-and-its-spectrum.md): the eigenvalues $2c^{-k}$ of the linearization at the Gaussian solution, which cross $1$ at the critical values $c_k$

## Expansion

Break into, following §§2–7 of the source (which treats $r = 2$): the spectral properties of the linearized operators $L_f$ for $f$ near the fixed point $f \equiv 1$ of the reduced equation (Theorem 3.1); a $k$-dimensional family of test functions and the inductive conditions $(U_n)$ on its iterates (§4); Lemmas 1–3 (proved in §§5–7), which propagate $(U_n)$; and the selection of the one point of the family on the stable separatrix of the solution, whose iterates converge to $f_\varepsilon$.

## Remarks

The source's claims beyond the statement above:

- "It is possible to show that the branches $f_\varepsilon$ for $k > 1$ are thermodynamically unstable. The branch $f_\varepsilon$ for $k = 1$ is thermodynamically stable (see § 8 of this paper)" (§1).
- "During the proof we discuss in detail only the case $r = 2$ and $Q = (t_1 + t_2)^2$ which corresponds to Dyson's hierarchical model. The general case can be treated by obvious modifications" (§1).
- The source introduces its method as "an adaptation of the methods of the finite-dimensional case" of bifurcation from a fixed point, with "much in common with the widely-known Hadamard–Perron theorem" (§2).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1 ((1.3), (1.4) and Theorem 1, pp. 248–249) and §§2–7 (the proof).
