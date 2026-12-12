# f-divergence data-processing equivalence for dichotomies

For two statistical dichotomies $\mathcal{E} = \{P_0, P_1\}$ and $\mathcal{F} = \{Q_0, Q_1\}$ on standard Borel spaces, $\mathcal{E} \succeq \mathcal{F}$ holds if and only if $D_f(P_1 \| P_0) \ge D_f(Q_1 \| Q_0)$ for every convex function $f : [0, \infty) \to \mathbb{R}$ with $f(1) = 0$, equivalently for all hockey-stick divergences $E_\gamma$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_0, P_1\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_0, Q_1\})$ be statistical dichotomies ($\Theta = \{0, 1\}$) with $(\mathcal{Y}, \mathcal{B})$ a standard Borel space. For any convex continuous function $f : [0, \infty) \to \mathbb{R}$ with $f(1) = 0$ and recession slope $f'(\infty) = \lim_{t \to \infty} f(t)/t \in (-\infty, \infty]$, define the general Csiszár $f$-divergence of probability measures $P, Q$ via $\mu = P + Q$ with densities $p = dP/d\mu$ and $q = dQ/d\mu$ by

$$
D_f(P \| Q) = \int_{\{q > 0\}} q\,f\!\left(\frac{p}{q}\right) d\mu + f'(\infty)\,P(\{q = 0\}) \in [0, \infty],
$$

with $0 \cdot \infty = 0$. For $\gamma \ge 0$, let $E_\gamma(P \| Q) = \int_{\mathcal{X}} (p - \gamma q)_+\,d\mu$ be the general hockey-stick divergence (corresponding to $f_\gamma(t) = (t - \gamma)_+ - (1 - \gamma)_+$ up to the additive constant $(1 - \gamma)_+$). Then the following are equivalent:

1. $\mathcal{E} \succeq \mathcal{F}$, i.e. there exists a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$ with $K P_0 = Q_0$ and $K P_1 = Q_1$.
2. $D_f(P_1 \| P_0) \ge D_f(Q_1 \| Q_0)$ for every convex continuous function $f : [0, \infty) \to \mathbb{R}$ satisfying $f(1) = 0$ and $f'(\infty) < \infty$.
3. $E_\gamma(P_1 \| P_0) \ge E_\gamma(Q_1 \| Q_0)$ for every $\gamma \ge 0$.

## Proof sketch

$(1) \implies (2)$: Writing the perspective function $\tilde{f}(u, v) = v f(u/v)$ for $v > 0$, $\tilde{f}(u, 0) = u f'(\infty)$ on $[0, \infty)^2$ yields a positively homogeneous continuous convex function on $\Delta_1$ whenever $f'(\infty) < \infty$. Then $D_f(P_1 \| P_0) = 2 \int_{\Delta_1} \tilde{f}(z_1, z_0)\,\mu_{\mathcal{E}}(dz)$, so $\mu_{\mathcal{E}} \succeq_{\mathrm{cx}} \mu_{\mathcal{F}}$ from the Blackwell–Sherman–Stein theorem directly implies $D_f(P_1 \| P_0) \ge D_f(Q_1 \| Q_0)$.

$(2) \implies (3)$ follows by taking the piecewise-linear convex functions $f_\gamma(t) = (t - \gamma)_+ - (1 - \gamma)_+$ for $\gamma \ge 0$, which satisfy $f_\gamma(1) = 0$, $f_\gamma'(\infty) = 1 < \infty$, and $D_{f_\gamma}(P_1 \| P_0) = E_\gamma(P_1 \| P_0) - (1 - \gamma)_+$.

$(3) \implies (1)$: On the one-dimensional simplex $\Delta_1 = \{(1-s, s) : s \in [0, 1]\}$, every continuous convex function $\phi : [0, 1] \to \mathbb{R}$ is a uniform limit of nonnegative linear combinations of affine functions and hinge functions $s \mapsto (s - c)_+$ ($c \in (0, 1)$). Since $(s - c)_+ = (1 - c)\bigl(s - \frac{c}{1-c}(1-s)\bigr)_+$ corresponds to $E_\gamma(P_1 \| P_0)$ at $\gamma = c/(1 - c) \ge 0$ (and $\mu_{\mathcal{E}}, \mu_{\mathcal{F}}$ share the barycenter $1/2$), condition (3) implies $\int_{\Delta_1} \phi\,d\mu_{\mathcal{E}} \ge \int_{\Delta_1} \phi\,d\mu_{\mathcal{F}}$ for all continuous convex $\phi$ on $\Delta_1$, which by the Blackwell–Sherman–Stein theorem is equivalent to $\mathcal{E} \succeq \mathcal{F}$.

## Depends on

- [Blackwell–Sherman–Stein randomization theorem](blackwell-sherman-stein-theorem.md)
- [f-divergence on a finite alphabet](../../../../../InformationTheory/information-inequalities/f-divergences/f-divergence.md)
- [Hockey-stick divergence](../../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/hockey-stick-divergence.md)

## Proof depends on

- [Blackwell–Sherman–Stein randomization theorem](blackwell-sherman-stein-theorem.md)

## Sources

- D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24(2) (1953), 265–272, Theorem 10, [DOI:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 3.3.1 and Section 3.4, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- F. Liese and I. Vajda, "On divergences and informations in statistics and information theory", *IEEE Transactions on Information Theory* 52(10) (2006), 4394–4412, Theorem 14, [DOI:10.1109/TIT.2006.881731](https://doi.org/10.1109/TIT.2006.881731).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, Chapter 7 and Section 30.2, [DOI:10.1017/9781108935241](https://doi.org/10.1017/9781108935241).
