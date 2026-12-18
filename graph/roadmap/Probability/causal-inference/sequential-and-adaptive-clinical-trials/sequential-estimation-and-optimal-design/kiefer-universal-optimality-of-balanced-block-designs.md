# Kiefer's universal optimality of balanced block designs

A balanced incomplete block design is optimal for comparing treatments under every reasonable criterion at once: its information matrix is completely symmetric with maximal trace, which makes it universally optimal.

**Theorem (Kiefer).** Consider block designs $d$ for $v$ treatments in $b$ blocks of size $k < v$, under the additive model $y_{ij} = \mu + \tau_{d(i,j)} + \beta_i + \varepsilon_{ij}$ with uncorrelated homoscedastic errors, and let $C_d = R_d - N_d K^{-1} N_d^\top$ be the information matrix for treatment effects ($R_d$ the diagonal matrix of replications, $N_d$ the treatment-block incidence matrix, $K = kI_b$). Let $\mathcal{D}$ be the class of all such designs. If $d^\ast \in \mathcal{D}$ satisfies (i) $C_{d^\ast}$ is completely symmetric, $C_{d^\ast} = a I_v + c J_v$, and (ii) $\operatorname{tr} C_{d^\ast} = \max_{d \in \mathcal{D}} \operatorname{tr} C_d$, then $d^\ast$ is universally optimal: for every function $\Phi$ on nonnegative definite matrices with zero row sums that is convex, invariant under simultaneous permutation of rows and columns, and nonincreasing under scaling ($\Phi(tC)$ nonincreasing in $t \ge 0$),

$$
\Phi(C_{d^\ast}) = \min_{d \in \mathcal{D}} \Phi(C_d).
$$

In particular every balanced incomplete block design (each pair of treatments together in the same number $\lambda$ of blocks) is universally optimal, hence A-, D- and E-optimal, among block designs with the same $(v, b, k)$.

## Expansion

The node needs: the derivation of $C_d$ from the normal equations after eliminating block effects; the fact that all $C_d$ have zero row sums; symmetrization: averaging $P C_d P^\top$ over all permutation matrices $P$ gives a completely symmetric matrix $\bar C_d$ with the same trace, and convexity plus permutation invariance give $\Phi(\bar C_d) \le \Phi(C_d)$; the observation that completely symmetric matrices with zero row sums are multiples of $I_v - J_v/v$, so maximal trace and monotonicity under scaling finish the argument; and the computation that for a BIBD $C = \frac{\lambda v}{k}(I - J/v)$ with maximal trace $b(k-1)$.

## Depends on

- [One-way ANOVA $F$ test](../../../linear-models-multivariate/cochran-s-theorem/analysis-of-variance/has-law-one-way-anova-f.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Proof depends on

- [One-way ANOVA $F$ test](../../../linear-models-multivariate/cochran-s-theorem/analysis-of-variance/has-law-one-way-anova-f.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Sources

- J. Kiefer, "Construction and optimality of generalized Youden designs", *A Survey of Statistical Design and Linear Models (North-Holland)*, 1975, Proposition 1 (reprinted in Jack Carl Kiefer Collected Papers III (Springer, 1985)), <https://doi.org/10.1007/978-1-4615-6660-1_20>.
- J. Kiefer, "On the nonrandomized optimality and randomized nonoptimality of symmetrical designs", *The Annals of Mathematical Statistics*, 1958, Section 3, <https://doi.org/10.1214/aoms/1177706530>.
