# Parisi formula for general mixed p-spin spherical models

For every mixed $p$-spin spherical model, odd interactions included and with no external field, the limiting free energy equals the infimum of the spherical Parisi functional.

For $N \ge 1$ let $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\| = \sqrt N\}$, with normalized surface measure $\lambda_N$. Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$. The *mixed $p$-spin spherical Hamiltonian* is

$$H_N(\sigma) = \sum_{p \ge 1} \beta_p H_{N,p}(\sigma), \qquad H_{N,p}(\sigma) = \frac{1}{N^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

with i.i.d. standard Gaussian $g_{i_1, \dots, i_p}$, so that $\mathbb{E} H_N(\sigma^1) H_N(\sigma^2) = N \xi(R_{1,2})$ for the overlap $R_{1,2} = N^{-1} \sum_{i \le N} \sigma^1_i \sigma^2_i$. Its partition function is $Z_N = \int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma)$.

**Theorem (Chen, Theorem 1).** For every such mixture $\xi$,

$$\lim_{N \to \infty} \frac1N \mathbb{E} \log Z_N = \inf_x \mathcal P(x),$$

where the infimum is over all distribution functions $x$ given by triplets $(k, \mathbf m, \mathbf q)$, and $\mathcal P$ is the [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md).

## Depends on

- [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md)

## Proof depends on

- [Guerra's replica-symmetry-breaking bound for spherical mixed p-spin models](guerra-bound-for-spherical-mixed-p-spin-models.md): the upper bound
- [Aizenman–Sims–Starr scheme for spherical mixed p-spin models](spherical-aizenman-sims-starr-scheme.md): the lower bound, here for the perturbed Hamiltonian
- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the identities of the asymptotic Gibbs measures under the perturbation
- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): the asymptotic Gibbs measures generating the limiting overlap arrays
- [Panchenko's ultrametricity theorem for spin-glass overlaps](../interpolation-and-cavity-methods/panchenko-ultrametricity-theorem.md): ultrametricity of their supports
- [Ruelle probability cascades](ruelle-probability-cascades.md): the cascades that identify the discretized asymptotic Gibbs measures

## Expansion

Break into, following §3 of the source: (1) the Aizenman–Sims–Starr scheme for the Hamiltonian with a small perturbation $H^{\mathrm{pert}}_N$, (3.1) (Proposition 1), and the Ghirlanda–Guerra identities along a sequence of perturbation parameters (Proposition 2 and (3.3)–(3.4)); (2) continuity of the cavity functional $\Psi_M$ in the law of a Gram–de Finetti overlap array (Lemma 6); (3) the identification, through ultrametricity and the Baffioni–Rosati theorem, of the discretized asymptotic Gibbs measures with Ruelle probability cascades, which gives $\Psi_M(\mathcal L^M_k) = \mathcal P_M(x^M_k)$ ((3.7)–(3.8)); (4) the Lipschitz bound $|\mathcal P_M(x) - \mathcal P_M(x')| \le \frac{\xi'(1)}{2} \int_0^1 |x(q) - x'(q)|\, dq$ (Lemma 7), and the limit over $M$ and the discretization in the proof of Theorem 1.

## Remarks

The source's claims beyond the statement above. "The quantity in the limit on the left-hand side of (1.3) is usually called the free energy of this model and the formula on the right-hand side of (1.3) is the famous Parisi formula in the spherical form, which is also known to have the Crisanti-Sommers representation [4] (see Theorem 4.1 in [16]). Of course, one may also consider the model in the present of external field and prove the equation (1.3), but for the clarity of our discussion, we will only consider the Hamiltonian of the form (1.2)." (§1). The source's abstract: "The Parisi formula for the free energy in the spherical models with mixed even $p$-spin interactions was proven in Michel Talagrand [16]." The Crisanti–Sommers form is stated in [Talagrand–Chen Parisi formula in Crisanti–Sommers form](talagrand-chen-parisi-formula-in-crisanti-sommers-form.md).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580); numbering of arXiv:1204.5115v1 ([arXiv](https://arxiv.org/abs/1204.5115v1)): §1 (the model (1.1)–(1.2) and Theorem 1) and §3 (its proof).
