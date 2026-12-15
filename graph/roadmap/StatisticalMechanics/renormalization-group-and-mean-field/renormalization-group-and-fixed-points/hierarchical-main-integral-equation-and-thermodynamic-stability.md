# Main integral equation of hierarchical models and thermodynamically stable solutions

The block-spin densities of Dyson-type hierarchical models satisfy an exact recursion; its fixed-point form is the main integral equation, and a solution of it is thermodynamically stable when an open set of asymptotically hierarchical models reaches it at exactly one inverse temperature.

**Definition (Bleher–Sinai).** Fix an integer $r > 1$, a positive definite quadratic form

$$
Q(t_1, \dots, t_r) = g\Bigl(\frac{t_1 + \dots + t_r}{r}\Bigr)^2 + h\,\frac{t_1^2 + \dots + t_r^2}{r}
$$

with parameters $g, h$, and a parameter $c$ with $1 < c < r$.

- *Dyson's hierarchical model.* For $n \ge 1$ the volume $V_n$ has $r^n$ points and is divided into $r$ equal subvolumes $V_{n-1, i}$, $i = 1, \dots, r$. A configuration is a function $u : V_n \to \{-1, +1\}$, and the Hamiltonian is defined recursively by

$$
H_n(u) = \sum_{i=1}^r H_{n-1}(u_i) - c^n\, Q\bigl(s_1^{(n-1)}, \dots, s_r^{(n-1)}\bigr),
$$

where $u_i$ is the restriction of $u$ to $V_{n-1, i}$ and $s_i^{(n-1)} = r^{-(n-1)} \sum_{x \in V_{n-1, i}} u(x)$ is its mean spin.
- *The recursion.* Let $g_n(t; \beta)$ be the probability, under the Gibbs distribution in $V_n$ at inverse temperature $\beta$, that the mean spin $s^{(n)} = r^{-n} \sum_{x \in V_n} u(x)$ equals $t$, and let $\Xi_k(\beta)$ be the grand partition function in $V_k$. The *hierarchical recursion* is

$$
g_n(t; \beta) = \frac{\Xi_{n-1}^r(\beta)}{\Xi_n(\beta)} \sum_{(t_1 + \dots + t_r)/r = t} g_{n-1}(t_1; \beta) \cdots g_{n-1}(t_r; \beta)\, e^{\beta c^n Q(t_1, \dots, t_r)}.
$$

The *rescaled densities* are $f_n(z; \beta) = g_n(z c^{-n/2}; \beta)\, \Delta_n^{-1}$, with $\Delta_n = c^{n/2} r^{-n}$.
- *Asymptotically hierarchical models.* A model is *asymptotically hierarchical* if the hierarchical recursion holds for $n \ge n_0$, with an arbitrary family of initial distributions $g_{n_0}(t; \beta)$, defined for $\beta$ in a closed interval $[\beta^-, \beta^+]$ and of class $C^1$ in $\beta$. For a fixed interval $[\beta^-, \beta^+]$ the space of such families $\{g_{n_0}(t; \beta), \beta \in [\beta^-, \beta^+]\}$ carries its natural topology.
- *The main integral equation.* A function $f(z; \beta)$ of $z \in \mathbb{R}$ solves the *main integral equation* if

$$
f(z; \beta) = L(\beta) \int \cdots \int \prod_{i=1}^r f(z_i; \beta)\, e^{\beta Q(z_1, \dots, z_r)}\, \delta\Bigl(\sum_{i=1}^r z_i - \frac{r z}{\sqrt c}\Bigr) \prod_{i=1}^r dz_i,
$$

where $L(\beta)$ is the normalization factor.
- *Thermodynamic stability.* A solution $f(z; \beta)$, $0 < \beta < \infty$, of the main integral equation is *thermodynamically stable* if there are an integer $n_0$, a closed interval $[\beta^-, \beta^+]$ and an open set $\Omega$ of families $\{g_{n_0}(t; \beta), \beta \in [\beta^-, \beta^+]\}$ such that for every family in $\Omega$ there is one and only one $\beta^* \in [\beta^-, \beta^+]$ at which the rescaled densities $f_n(z; \beta^*)$ of the asymptotically hierarchical model converge weakly to $f(z; \beta^*)$ as $n \to \infty$.

## Depends on

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): the hierarchical model and its block-spin recursion

## Proof depends on

None: a definition has no proof.

## Remarks

The source's claims beyond the definition: the distributions $g_n$ of Dyson's hierarchical model satisfy the hierarchical recursion, which "easily follows" from the recursive form of $H_n$, and the main integral equation expresses the assumption that the rescaled densities $f_n(z; \beta)$ converge as $n \to \infty$ at $\beta = \beta_{cr}$ (§1). The source writes the convergence in the definition of thermodynamic stability as "$f_{n_0}(z; \beta^*)$ converge weakly to $f(z; \beta^*)$"; the convergence is that of the sequence $f_n(z; \beta^*)$, $n \ge n_0$. The source calls the main integral equation "the main integral equation in the theory of hierarchical models" (§1).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1, (1.1)–(1.3) and Definition 1 (pp. 248–249).
