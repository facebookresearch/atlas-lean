# Leblé–Serfaty large deviation principle for Coulomb and Riesz gases

For logarithmic ($d \in \{1, 2\}$), Coulomb ($d \ge 3$), and Riesz gases at any inverse temperature $\beta > 0$, the laws of the tagged empirical field satisfy a large deviation principle at speed $N$ with good rate function balancing renormalized electric energy against specific relative entropy.

Let $\mathbb{P}_{N,\beta}$ be the canonical Gibbs measure of a $d$-dimensional logarithmic ($d \in \{1, 2\}$), Coulomb ($d \ge 3$), or Riesz ($\max(0, d - 2) < s < d$) gas at inverse temperature $\beta > 0$ with admissible confining potential $V$ satisfying the regularity assumptions (H1)–(H5) of Leblé–Serfaty: the equilibrium measure $\mu_V$ has compact support $\Sigma$ with $C^1$ boundary (a finite union of closed intervals when $d = 1$) and a bounded Hölder-continuous density strictly positive in the interior of $\Sigma$ (and vanishing at most as a power at $\partial\Sigma$ when $d = 1$). Let $\overline{\mathfrak{P}}_{N,\beta}$ be the pushforward of $\mathbb{P}_{N,\beta}$ under the tagged empirical field map $\overline{\operatorname{Emp}}_N$ on $\mathcal{P}(\Sigma \times \operatorname{Config})$ equipped with the weak topology. Define the microscopic free-energy functional

$$
\overline{\mathcal{F}}_\beta^{\mu_V}(\bar{P}) := \frac{\beta}{2}\, \overline{\mathbb{W}}(\bar{P}, \mu_V) + \overline{\operatorname{ent}}[\bar{P} \mid \mathbf{\Pi}^1].
$$

Then for every $\beta > 0$, the sequence $(\overline{\mathfrak{P}}_{N,\beta})_{N \ge 1}$ satisfies a large deviation principle at speed $N$ with good rate function

$$
\mathcal{J}_\beta^{\mu_V}(\bar{P}) := \overline{\mathcal{F}}_\beta^{\mu_V}(\bar{P}) - \inf_{\bar{Q}} \overline{\mathcal{F}}_\beta^{\mu_V}(\bar{Q}).
$$

In particular, $\overline{\mathfrak{P}}_{N,\beta}$ concentrates asymptotically on minimizers of the competition between the ordering renormalized energy $\frac{\beta}{2}\overline{\mathbb{W}}$ and the disordering entropy $\overline{\operatorname{ent}}[\cdot \mid \mathbf{\Pi}^1]$.

## Depends on

- [Large deviation principle at speed $a_N$](../../../../large-deviations/large-deviation-principle/satisfies-ldpat-speed.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Large deviation principle at speed $a_N$](../../../../large-deviations/large-deviation-principle/satisfies-ldpat-speed.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Expansion

Decompose the Leblé–Serfaty LDP proof into four modular components following *Invent. Math.* 210 (2017):

1. **Reference Poisson LDP at speed $N$:** establish the tagged-field large deviation principle for $N$ i.i.d. uniform points on $\Sigma$ with rate function $\overline{\operatorname{ent}}[\cdot \mid \mathbf{\Pi}^1] - |\Sigma| + 1 + \log|\Sigma|$ (corresponding to $\overline{\operatorname{ent}}[\cdot \mid \mathbf{\Pi}^1] - |\Sigma| + 1$ relative to unnormalized Lebesgue measure on $\Sigma^N$, as in Leblé–Serfaty Section 7).
2. **Lower semicontinuity and upper bound:** prove lower semicontinuity and compactness of sublevel sets of $\overline{\mathbb{W}}(\cdot, \mu_V)$ and combine the electric energy splitting with the reference LDP to obtain the LDP upper bound.
3. **Screening and regularization:** given a target stationary point process $P$ of finite energy and entropy, construct screened electric fields on large cubes $[-R/2, R/2]^d$ with zero normal boundary flux and regularized minimal point separation, changing energy and entropy by $o_R(1)$.
4. **Gluing and LDP lower bound:** tile $\Sigma$ with screened cubes whose local densities match $\mu_V(x)$ and apply a volume-of-configurations lower bound matching $\overline{\operatorname{ent}}[\bar{P} \mid \mathbf{\Pi}^1]$ to prove the matching LDP lower bound.

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. 210 (2017), no. 3, 645–757, [DOI](https://doi.org/10.1007/s00222-017-0738-0), Section 1.4, Theorem 1.
