# Enough low-energy configurations near a tagged empirical field

Use the [Leblé–Serfaty reference product law](leble-serfaty-reference-field-large-deviations.md) $Q_{N,\beta}$ and the [microscopic next-order energy](leble-serfaty-energy-liminf-and-gibbs-upper-bound.md) $w_N(X_N,\mu_V)$. Let $\bar P$ be a stationary tagged target with normalized Lebesgue tag marginal on $\Sigma$ and total integrated conditional intensity $1$, meaning $\int_\Sigma\mathbb E_{\bar P^x}[C(Q_1)]dx=1$ for the unit cube $Q_1$. Let $\delta_1,\delta_2>0$ and put

$$
T_N(\bar P,\delta_2)=\{X_N:w_N(X_N,\mu_V)\le\overline{\mathbb W}(\bar P,\mu_V)+\delta_2\}.
$$

Here $\overline{\mathbb W}$ is the tagged renormalized energy, and $T_N$ imposes no restriction when that energy is $+\infty$. Write $\Sigma$ for the support of $\mu_V$, $\omega=\{x:\zeta(x)=0\}$ for the zero set of the effective confinement in the reference law, and $|\cdot|$ for Lebesgue volume. The entropy $\overline{\operatorname{ent}}[\bar P\mid\Pi^1]$ is the tagged specific relative entropy against the unit-intensity Poisson law, integrated against unnormalized Lebesgue measure. With $B(\bar P,\delta_1)$ a ball for the weak topology,

$$
\liminf_{N\to\infty}\frac1N\log Q_{N,\beta}
\bigl(\{\overline{\operatorname{Emp}}_N\in B(\bar P,\delta_1)\}\cap T_N(\bar P,\delta_2)\bigr)
\ge-\overline{\operatorname{ent}}[\bar P\mid\Pi^1]-(\log|\omega|-|\Sigma|+1).
$$

The exponent is for the intersection, not for the conditional law given the energy bound. The entropy and constant are the same as for the reference-law lower bound without the energy constraint.

## Depends on

- [Lower bounds and the support conditioning for the Leblé–Serfaty reference law](leble-serfaty-reference-field-large-deviations.md)
- [Microscopic energy lower limit and the tagged-field Gibbs upper bound](leble-serfaty-energy-liminf-and-gibbs-upper-bound.md)

## Proof depends on

- [Poisson and fixed-count bounds for tagged empirical fields](poisson-and-fixed-count-tagged-field-bounds.md)
- [Screening an electric field in a rectangle](leble-serfaty-screening-in-a-rectangle.md)
- [Regularizing close pairs in a finite point configuration](leble-serfaty-regularization-of-close-pairs.md)
- [Lower bounds and the support conditioning for the Leblé–Serfaty reference law](leble-serfaty-reference-field-large-deviations.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §4.1.2, Proposition 4.2 and equations (4.2), (4.4)–(4.5) (pp. 24–25). See §6 for the construction, including Lemmas 6.2–6.3 (interior tiling and integer masses), 6.5–6.6 (approximating and modifying microstates), and 6.17 and (6.60) (boundary completion and the returned volume factor).
