# Sandier–Serfaty electric energy splitting and jellium renormalized energy

The Sandier–Serfaty electric formulation defines the **jellium renormalized energy** $\mathbb{W}$ of infinite point configurations via smeared electric fields and records the exact splitting of the $N$-particle Coulomb Hamiltonian into mean-field energy, logarithmic self-energy, and microscopic electric energy.

Let $d \ge 2$ and let $g(x) = -\log|x|$ ($d = 2$) or $g(x) = |x|^{2-d}$ ($d \ge 3$) be the Coulomb kernel satisfying $-\Delta g = c_d \delta_0$ (with $c_2 = 2\pi$ and $c_d = (d - 2)|S^{d-1}|$ for $d \ge 3$; the one-dimensional logarithmic case $d = 1$ is handled analogously by embedding $\mathbb{R}$ in $\mathbb{R}^2$ via the Caffarelli–Silvestre extension). Given an equilibrium measure $\mu_V$ with support $\Sigma = \operatorname{supp}(\mu_V)$ and effective potential $\zeta(x) := U_{\mu_V}(x) + \frac{1}{2} V(x) - c_V \ge 0$ (vanishing on $\Sigma$), let $\vec{X}_N = (x_1, \dots, x_N) \in (\mathbb{R}^d)^N$.

1. **Smeared electric field and energy splitting:** For smearing radius $\eta > 0$, let $\delta_{x_i}^{(\eta)}$ denote the uniform probability measure on the sphere $\partial B(x_i, \eta)$, and define the smeared electric field $E_{N,\eta} := \nabla g * \bigl(\sum_{i=1}^N \delta_{x_i}^{(\eta)} - N \mu_V\bigr)$. Then the $N$-particle Hamiltonian admits the exact splitting

    $$
    \mathcal{H}_N(\vec{X}_N) = N^2 \mathcal{I}_V(\mu_V) + 2 N \sum_{i=1}^N \zeta(x_i) + \lim_{\eta \downarrow 0} \left(\frac{1}{c_d} \int_{\mathbb{R}^d} |E_{N,\eta}|^2 - N g(\eta)\right),
    $$

    where rescaling to microscopic coordinates $x'_i = N^{1/d} x_i$ extracts the exact self-interaction shift $-\frac{N}{d}\log N$ in the logarithmic case $d = 2$ (and likewise $-N\log N$ in $d = 1$).

2. **Jellium renormalized energy $\mathbb{W}$:** For an infinite point configuration $\mathcal{C}$ in $\mathbb{R}^d$ of unit background density and an electric vector field $E$ satisfying $-\operatorname{div} E = c_d(\mathcal{C} - 1)$ in $\mathcal{D}'(\mathbb{R}^d)$ with smeared field $E_\eta$, its **renormalized energy** is defined by

    $$
    \mathcal{W}(E) := \lim_{\eta \downarrow 0} \limsup_{R \to \infty} \left(\frac{1}{R^d} \int_{[-R/2, R/2]^d} \frac{|E_\eta|^2}{c_d} - g(\eta)\right),
    $$

    and $\mathbb{W}(\mathcal{C}) := \inf_E \mathcal{W}(E)$ over admissible electric fields compatible with $\mathcal{C}$ (extended by integration to stationary point processes $P$ and tagged empirical fields $\bar{P}$ with background $\mu_V$ as $\overline{\mathbb{W}}(\bar{P}, \mu_V)$).

## Depends on

- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)

## Proof depends on

- [The logarithmic potential recovers its measure](../spectral-laws-and-dyson-bm/laplacian-of-the-logarithmic-potential.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)

## Sources

- S. Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2015), [EMS](https://doi.org/10.4171/152), Chapter 1, Section 1.3 and Chapter 3, Section 3.1.
- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. 210 (2017), no. 3, 645–757, [DOI](https://doi.org/10.1007/s00222-017-0738-0), Section 2.7 and Section 3.1.
