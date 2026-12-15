# Bleher–Sinai non-Gaussian solutions of the hierarchical equation

For Dyson's form of the main integral equation of hierarchical models, just below each critical value $c_k = 2^{1/(k+1)}$ there is a non-Gaussian solution, bounded by a Gaussian with an extra decay factor $\exp(-A_0 \varepsilon |z|^\alpha)$.

Let $r = 2$ and $Q(t_1, t_2) = c\bigl(\frac{t_1 + t_2}{2}\bigr)^2$, the case $g = c$, $h = 0$ of the [main integral equation of hierarchical models](hierarchical-main-integral-equation-and-thermodynamic-stability.md). For $k = 1, 2, \dots$ let $c_k = 2^{1/(k+1)}$ and, for $c < c_k$, let $\varepsilon = c_k - c$.

**Theorem (Bleher–Sinai, 1975, Theorem 1).** For every $k = 1, 2, \dots$ there is $\delta_k > 0$ such that for every $\varepsilon$ with $0 < \varepsilon \le \delta_k$ there exists a normed solution $f_\varepsilon(z)$ of the main integral equation at $\beta = 1$,

$$
f_\varepsilon(z) = L_\varepsilon \int\!\!\int f_\varepsilon(z_1)\, f_\varepsilon(z_2)\, e^{Q(z_1, z_2)}\, \delta\Bigl(z_1 + z_2 - \frac{2 z}{\sqrt c}\Bigr)\, dz_1\, dz_2,
$$

with

$$
0 < f_\varepsilon(z) \le 2\sqrt{\frac{a_0}{\pi}}\, \exp\bigl[-\bigl(a_0 z^2 + A_0\, \varepsilon\, |z|^\alpha\bigr)\bigr], \qquad a_0 = \frac{c}{2 - c},
$$

where $A_0 = A_0(k) > 0$ and $\alpha$ is the root of $c^\alpha = 2$.

## Depends on

- [Main integral equation of hierarchical models and thermodynamically stable solutions](hierarchical-main-integral-equation-and-thermodynamic-stability.md)

## Proof depends on

- [Gaussian solution of the main integral equation of hierarchical models](hierarchical-gaussian-solution.md): the Gaussian solution, the fixed point $f \equiv 1$ of the reduced equation from which the branch bifurcates

## Expansion

Break into, following §§2–7 of the source: the spectrum of the linearized operator $L_1$ at $f \equiv 1$ of the reduced equation (2.1) (§2); the spectral properties of the linearized operators $L_f$ for $f$ near $1$ (Theorem 3.1); a $k$-dimensional family of test functions and the inductive conditions $(U_n)$ and $(V_n)$ on its iterates (§4); Lemmas 1–3 (proved in §§5–7), which propagate them; and the selection of the one point of the family on the stable separatrix of the solution, whose iterates converge to $f_\varepsilon$.

## Remarks

The source's claims beyond the statement above. "These solutions $f_\varepsilon(z)$ continuously depend on $\varepsilon$ for any fixed $z$." (Theorem 1). "It is possible to show that the branches $f_\varepsilon$ for $k > 1$ are thermodynamically unstable. The branch $f_\varepsilon$ for $k = 1$ is thermodynamically stable (see § 8 of this paper)." (§1). "During the proof we discuss in detail only the case $r = 2$ and $Q = (t_1 + t_2)^2$ which corresponds to Dyson's hierarchical model. The general case can be treated by obvious modifications." (§1).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1 ((1.3), (1.4) and Theorem 1, pp. 248–249) and §§2–7 (the proof, pp. 249–268). The source states Theorem 1 for every $r$, with $c_k = r^{1/(k+1)}$, $a_0 = (h + g)/(r - c)$ and $c^\alpha = r$. Its §2 writes the equation of its detailed case as $f(z; \beta) = L_c e^{\beta z^2} \int f(z/\sqrt c + u; \beta) f(z/\sqrt c - u; \beta)\, du$ with $a_0(\beta) = \beta c/(2 - c)$, which is the main integral equation for the form $c((t_1 + t_2)/2)^2$ of this page; it calls that form $(t_1 + t_2)^2$. It writes $A_0 = A_0(k)$; its proof bounds the solution of the reduced equation by $\exp(-(\varepsilon'/2)|z|^\alpha)$ with $\varepsilon' = \varepsilon p_0$, $p_0 > 0$ the leading coefficient of $G_{2k}(\sqrt\gamma z)$ (§3, (3.4), and §4, p. 260), and it works there with $\alpha = 2(\log_2 c)^{-1}$; its proof does not address the continuity in $\varepsilon$.
