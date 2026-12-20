# Guerra's replica-symmetry-breaking bound for spherical mixed p-spin models

The upper limit of the free energy of the spherical mixed $p$-spin model is at most the infimum of its Parisi functional.

For $N \ge 1$ let $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\| = \sqrt N\}$, with normalized surface measure $\lambda_N$. Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$. The *mixed $p$-spin spherical Hamiltonian* is

$$H_N(\sigma) = \sum_{p \ge 1} \beta_p H_{N,p}(\sigma), \qquad H_{N,p}(\sigma) = \frac{1}{N^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

with i.i.d. standard Gaussian $g_{i_1, \dots, i_p}$, so that $\mathbb{E} H_N(\sigma^1) H_N(\sigma^2) = N \xi(R_{1,2})$ for the overlap $R_{1,2} = N^{-1} \sum_{i \le N} \sigma^1_i \sigma^2_i$. Its partition function is $Z_N = \int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma)$.

**Theorem (Guerra; Talagrand).** For every such mixture $\xi$,

$$\limsup_{N \to \infty} \frac1N \mathbb{E} \log Z_N \le \inf_x \mathcal P(x),$$

where the infimum is over all distribution functions $x$ given by triplets $(k, \mathbf m, \mathbf q)$, and $\mathcal P$ is the [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md).

## Depends on

- [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md)

## Proof depends on

- [Ruelle probability cascades](ruelle-probability-cascades.md): the cascade that Guerra's interpolation compares $H_N$ with
- [Talagrand's positivity principle for spin-glass overlaps](talagrand-positivity-principle.md): nonnegativity of the overlaps, which extends the bound to mixtures with odd $p \ge 3$
- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the identities from which the positivity principle is deduced
- [Free-energy stability under a spherical mixed p-spin perturbation](spherical-mixed-p-spin-perturbation-free-energy-stability.md): adding Chen’s perturbation changes the normalized expected log partition function by a quantity tending to zero, so it preserves the limsup

## Expansion

The [free-energy stability lemma](spherical-mixed-p-spin-perturbation-free-energy-stability.md) shows that the perturbed and unperturbed normalized expected log partition functions have the same limsup. The remaining steps are to develop the spherical Guerra interpolation for mixtures with no odd interactions of order at least three (Talagrand 2006, §3), and to explain how the Ghirlanda–Guerra identities, obtained by perturbing the Hamiltonian, yield Talagrand’s positivity principle and how that principle extends the interpolation bound to general mixtures (Talagrand 2003; Talagrand 2011, §12.3 and Theorem 14.4.4).

## Remarks

The source's claims beyond the statement above. "Our argument is started with Guerra's replica symmetry breaking interpolation scheme in the spherical models (see Section 3 in [16]). In the case when $p$-spin interactions for odd $p \ge 3$ are not present in (1.2), this scheme implies that the upper limit of the free energy is bounded from above by $\inf_x \mathcal P(x)$. The fact that this bound still holds in the general mixed $p$-spin case relies on Talagrand's positivity principle on the overlap (see [15] and Section 12.3 in [18]) that is deduced from the validity of the G.G. identities [6] derived by a perturbation trick on the Hamiltonian. This part of the argument is well-known and has been used in several places." (§3).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1 (the model (1.1)–(1.2)) and the opening of §3, which states this bound as known, citing M. Talagrand, "Free energy of the spherical mean field model", *Probability Theory and Related Fields* 134 (2006), 339–382, Section 3; M. Talagrand, "On Guerra's broken replica-symmetry bound", *C. R. Math. Acad. Sci. Paris* 337 (2003), 477–480; and M. Talagrand, *Mean-Field Models for Spin Glasses*, Springer, 2011, Section 12.3 and Theorem 14.4.4.
