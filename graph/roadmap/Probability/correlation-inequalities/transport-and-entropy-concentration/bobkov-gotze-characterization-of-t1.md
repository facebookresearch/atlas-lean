# Bobkov-Götze characterization of the T1 transport inequality

The W1 transport-entropy inequality is equivalent to uniform sub-Gaussian concentration of Lipschitz functions, and holds exactly when the squared distance has a finite exponential moment.

**Theorem (Bobkov and Götze; Djellout, Guillin and Wu).** Let $(\mathcal X,d)$ be a Polish metric space, $x_0\in\mathcal X$, and let $\mathcal P_1$ be the set of Borel probability measures $\nu$ on $\mathcal X$ with $\int d(x_0,x)\,\nu(dx)<\infty$. Let $\mu\in\mathcal P_1$. For $C>0$ the following are equivalent:

1. $W_1(\nu,\mu)\le\sqrt{2C\,H(\nu\mid\mu)}$ for every $\nu\in\mathcal P_1$, where $W_1$ is the Wasserstein-1 distance and $H(\nu\mid\mu)\in[0,\infty]$ the relative entropy;
2. for every $1$-Lipschitz $f:\mathcal X\to\mathbb{R}$ and every $\lambda\in\mathbb{R}$,

$$
\int_{\mathcal X}e^{\lambda(f-\int f\,d\mu)}\,d\mu\le e^{C\lambda^2/2}.
$$

Moreover, $\mu$ satisfies 1 for some $C<\infty$ if and only if $\iint e^{a\,d(x,y)^2}\mu(dx)\,\mu(dy)<\infty$ for some $a>0$.

## Expansion

The equivalence follows from the Kantorovich-Rubinstein duality $W_1(\nu,\mu)=\sup_{f\ \text{1-Lip}}(\int fd\nu-\int fd\mu)$ and the Donsker-Varadhan variational formula $\log\int e^{g}d\mu=\sup_\nu(\int gd\nu-H(\nu\mid\mu))$: inequality 2 for all $\lambda$ is the Legendre dual of inequality 1. The integrability criterion uses a coupling argument and an explicit bound of the Laplace transform of Lipschitz functions by Gaussian moments of the distance. Pages needed: Kantorovich-Rubinstein duality, the Donsker-Varadhan formula and the Gaussian integrability criterion.

## Depends on

- [Wasserstein distance of order $p$](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Relative entropy of measures](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Relative entropy of measures](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Kantorovich–Rubinstein formula](../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Donsker–Varadhan variational formula](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- S. G. Bobkov and F. Götze, Exponential integrability and transportation cost related to logarithmic Sobolev inequalities, Journal of Functional Analysis 163(1) (1999), 1-28, Section 3 (transport inequalities and Gaussian concentration), <https://doi.org/10.1006/jfan.1998.3326>
- H. Djellout, A. Guillin and L. Wu, Transportation cost-information inequalities and applications to random dynamical systems and diffusions, Annals of Probability 32(3B) (2004), 2702-2732, Section 2 (integrability criterion for the W1 inequality), <https://doi.org/10.1214/009117904000000531>
