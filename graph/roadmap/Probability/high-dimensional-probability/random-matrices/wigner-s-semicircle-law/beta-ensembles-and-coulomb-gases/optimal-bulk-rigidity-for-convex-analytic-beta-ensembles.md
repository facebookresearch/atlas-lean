# Optimal bulk rigidity for beta-ensembles with uniformly convex analytic potential

For a real-analytic potential with $\inf V'' > 0$ and every $\beta > 0$, each point of a one-dimensional $\beta$-ensemble in the bulk lies within $N^{-1+\varepsilon}$ of its classical location, except on an event of probability at most $c_1 e^{-c_2 N^\delta}$.

Let $\beta > 0$ and let $V : \mathbb{R} \to \mathbb{R}$ be real analytic with $\inf_{x \in \mathbb{R}} V''(x) > 0$. For $N \ge 1$, let $\lambda_1 \le \dots \le \lambda_N$ be the points of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$, listed in increasing order. The [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) $\mu_V$ of $V$, the minimizer of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$, has a density $\rho_V$ supported on a single interval $[A,B]$. For $1 \le k \le N$, the **classical location** $\gamma_k$ is the least point of $[A,B]$ satisfying

$$
\int_{-\infty}^{\gamma_k} \rho_V(s)\, ds = \frac{k}{N}.
$$

In particular, $\gamma_N=B$.

Then for every $a > 0$ and $\varepsilon > 0$ there are constants $\delta, c_1, c_2 > 0$ such that for every $N \ge 1$ and every integer $k$ with $aN \le k \le (1 - a)N$,

$$
\mathbb{P}_{N,\beta,V}\bigl(|\lambda_k - \gamma_k| > N^{-1+\varepsilon}\bigr) \le c_1 e^{-c_2 N^\delta}.
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)

## Expansion

The source's proof (§3) has three steps, each a page a good expansion links:

1. **Initial estimate** (§3.1, Proposition 3.2): the same bound with $N^{-1/2+\varepsilon}$ in place of $N^{-1+\varepsilon}$. It is a consequence of the concentration estimate (3.12) at scale $N^{-1/2}$, which the logarithmic Sobolev inequality gives for convex $V$, and of Corollary 3.5, which comes from an analysis of the loop equation (3.13) (Lemmas 3.3–3.4) using the one-cut form (3.3)–(3.4) of $\rho_V$, whose analytic factor $r$ has no zero on $\mathbb{R}$ for convex $V$.
2. **Locally constrained measures** (§3.2, Lemmas 3.8–3.9, Corollary 3.10): measures in which blocks of consecutive points are confined near their classical locations. Their improved convexity (Lemma 3.8), with the local criterion for the logarithmic Sobolev inequality of Lemma 3.9 (a consequence of the Brascamp–Lieb inequality), gives concentration of linear combinations $\sum_i v_i \lambda_i$ of the confined points with $\sum_i v_i = 0$.
3. **Induction on scales** (§3.3, Propositions 3.11–3.13, Lemmas 3.14–3.17): accuracy at scale $N^{-1+a}$ implies accuracy at scale $N^{-1+3a/4}$.

The theorem follows from Proposition 3.2 by iterating Proposition 3.11 (p. 20).

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5): §2, equations (2.1)–(2.2), p. 4; §3, the classical locations $\gamma_k$ and Theorem 3.1, p. 6; properties (a)–(c) of the equilibrium measure, p. 7; §§3.1–3.3, pp. 6–24.
