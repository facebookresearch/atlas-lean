# Main integral equation of hierarchical models and thermodynamically stable solutions

The mean-spin distributions of asymptotically hierarchical models satisfy an exact recursion, whose rescaled fixed-point form is the main integral equation; a solution of it is thermodynamically stable when a nonempty open set of such models reaches it at exactly one inverse temperature.

**Definition (Bleher–Sinai).** Fix an integer $r \ge 2$, a parameter $c$ with $1 < c < r$, and the quadratic form

$$
Q(t_1, \dots, t_r) = g\Bigl(\frac{t_1 + \dots + t_r}{r}\Bigr)^2 + h\,\frac{t_1^2 + \dots + t_r^2}{r}
$$

with parameters $g, h$ such that $h + g > 0$ and $rg + ch > 0$.

- *Asymptotically hierarchical models.* For $k \ge 1$ let $M_k = \{(-r^k + 2m)/r^k : 0 \le m \le r^k\}$, the possible mean spins of $r^k$ spins $\pm 1$. An *asymptotically hierarchical model* is given by an integer $n_0$, a closed interval $[\beta^-, \beta^+]$ and a family of even probability distributions $g_{n_0}(t; \beta)$ on $M_{n_0}$, of class $C^1$ in $\beta \in [\beta^-, \beta^+]$. For $k > n_0$ its mean-spin distributions $g_k(t; \beta)$ on $M_k$ are given by the *hierarchical recursion*

    $$g_k(t; \beta) = L_k(\beta) \sum_{(t_1 + \dots + t_r)/r = t} \exp\bigl(\beta c^{k-1} Q(t_1, \dots, t_r)\bigr)\, g_{k-1}(t_1; \beta) \cdots g_{k-1}(t_r; \beta),$$

    the sum over $t_1, \dots, t_r \in M_{k-1}$, with $L_k(\beta)$ the normalizing constant. Its *rescaled densities* are $f_k(z; \beta) = g_k(z c^{-k/2}; \beta)\, \Delta_k^{-1}$, with $\Delta_k = c^{k/2} r^{-k}$.

- *The main integral equation.* A function $f(z; \beta)$ of $z \in \mathbb{R}$ solves the *main integral equation* if

    $$f(z; \beta) = L(\beta) \int \cdots \int \prod_{i=1}^r f(z_i; \beta)\, e^{\beta Q(z_1, \dots, z_r)}\, \delta\Bigl(\sum_{i=1}^r z_i - \frac{r z}{\sqrt c}\Bigr) \prod_{i=1}^r dz_i,$$

    where $L(\beta)$ is the normalization factor.

- *Thermodynamic stability.* A solution $f(z; \beta)$, $0 < \beta < \infty$, of the main integral equation is *thermodynamically stable* if there are an integer $n_0$, a closed interval $[\beta^-, \beta^+]$ and a nonempty open set $\Omega$ of families $\{g_{n_0}(t; \beta), \beta \in [\beta^-, \beta^+]\}$ such that for every family in $\Omega$ there is one and only one $\beta^* \in [\beta^-, \beta^+]$ at which the rescaled densities $f_n(z; \beta^*)$ of the asymptotically hierarchical model converge weakly to $f(z; \beta^*)$ as $n \to \infty$. Here $\Omega$ is open in a topology on the space of such families that the source calls natural without specifying it.

## Depends on

None: the definition introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Background

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): Dyson's model and its recursion $\mathcal R_c$ are the case $r = 2$, $g = c/2$, $h = 0$ of this setting

## Remarks

The source's claims beyond the statement above. "Making the change of coordinates $t = c^{-n/2} z$ and putting $\Delta_n = c^{n/2} r^{-n}$, $f_n(z; \beta) = g_n(z c^{-n/2}; \beta) \Delta_n^{-1}$ we obtain from (1.2) the following system of recurrent equations for functions $f_n(z; \beta)$" (Bleher–Sinai 1975, §1), the finite form of the main integral equation. "From the mathematical point of view, the previous assumption is equivalent to the assumption that the functions $f_n(z; \beta)$ converge at $n \to \infty$ to a limit and the limit function $f(z; \beta)$ of continuous argument $z$ satisfies the equation" (ibid.), followed by (1.3), where the previous assumption is that "for $\beta = \beta_{cr}$ the typical values of the mean spin have the order $c^{-n/2}$". "These inequalities determine the open set $\Omega$ which is deliberately non-empty in the space of all a.h.m." (Bleher–Sinai 1975, §8).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1, (1.1)–(1.3) and Definition 1 (pp. 248–249), and §8 (p. 269). Its Definition 1 writes the converging sequence as "$f_{n_0}(z; \beta^*)$", and its (1.1)–(1.2) print the coupling at level $n$ as $c^r Q$ and $e^{\beta c^n Q}$, with which its (1.2′) and (1.3), which carry $e^{\beta Q}$, would hold with $c\beta$ in place of $\beta$. This page uses the normalization of the recursion in Bleher–Sinai 1973, (1), with $e^{\beta c^{k-1} Q}$, for which they hold as printed.
- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604): §1 (the form $Q_r$ and the assumptions $h + g > 0$, $rg + ch > 0$, p. 25) and §2 (the recursion (1) and the values of the mean spin, p. 25).
