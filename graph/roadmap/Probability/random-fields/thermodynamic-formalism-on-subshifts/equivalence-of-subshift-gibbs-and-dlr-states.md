# Equivalence of subshift Gibbs states and one-dimensional DLR specifications

On a two-sided mixing subshift of finite type, the unique Bowen–Gibbs equilibrium state of a Hölder potential is the unique Dobrushin–Lanford–Ruelle (DLR) Gibbs probability measure for the associated one-dimensional lattice specification.

Let $(\Sigma_A, \sigma)$ be the two-sided mixing subshift of finite type associated with an essential primitive $0$-$1$ matrix $A$,

$$
\Sigma_A = \bigl\{x \in \mathcal{A}^{\mathbb{Z}} : A_{x_k, x_{k+1}} = 1 \text{ for all } k \in \mathbb{Z}\bigr\},
$$

endowed with the two-sided ultrametric $d_\theta(x, y) = \theta^{\inf\{|k| : x_k \neq y_k\}}$ ($\theta \in (0, 1)$), and let $\varphi \in \mathcal{F}_\theta(\Sigma_A, \mathbb{R})$ be a two-sided $\theta$-Hölder continuous potential. For every nonempty finite subset $\Lambda \subset \mathbb{Z}$ and every pair $x, y \in \Sigma_A$ agreeing outside $\Lambda$ ($x_k = y_k$ for all $k \notin \Lambda$), the bound

$$
\bigl|\varphi(\sigma^k x) - \varphi(\sigma^k y)\bigr| \le |\varphi|_\theta\,\theta^{\operatorname{dist}(k, \Lambda)}
$$

ensures absolute convergence of the relative energy sum

$$
\Delta H_\Lambda(x, y) = \sum_{k \in \mathbb{Z}} \bigl(\varphi(\sigma^k x) - \varphi(\sigma^k y)\bigr).
$$

Define the finite-volume Gibbs specification kernel $\gamma_\Lambda(x_\Lambda \mid y_{\Lambda^c})$ on admissible configurations extending $y_{\Lambda^c}$ by

$$
\gamma_\Lambda(x_\Lambda \mid y_{\Lambda^c}) = \frac{\exp\bigl(\Delta H_\Lambda(x_\Lambda y_{\Lambda^c}, y)\bigr)}{\sum_{z_\Lambda : z_\Lambda y_{\Lambda^c} \in \Sigma_A} \exp\bigl(\Delta H_\Lambda(z_\Lambda y_{\Lambda^c}, y)\bigr)}.
$$

Then a Borel probability measure $\mu$ on $\Sigma_A$ satisfies the DLR consistency equations

$$
\mu(\cdot \mid \mathcal{F}_{\Lambda^c})(y) = \gamma_\Lambda(\cdot \mid y_{\Lambda^c}) \qquad \mu\text{-a.s.}
$$

for all finite $\Lambda \subset \mathbb{Z}$ if and only if $\mu$ is the unique Bowen–Gibbs equilibrium state $\mu_\varphi$ on $(\Sigma_A, \sigma)$.

## Depends on

- [Bowen's Gibbs property for Ruelle equilibrium measures](bowen-gibbs-measure-property-on-subshifts.md)
- [Variational principle and uniqueness of equilibrium states on mixing subshifts](variational-principle-and-unique-equilibrium-state-on-sft.md)
- [Conditional distribution given the outside of a region](../gibbs-conditional-distributions/gibbs-conditional.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)

## Proof depends on

- [Bowen's Gibbs property for Ruelle equilibrium measures](bowen-gibbs-measure-property-on-subshifts.md)
- [Variational principle and uniqueness of equilibrium states on mixing subshifts](variational-principle-and-unique-equilibrium-state-on-sft.md)
- [Conditional distribution given the outside of a region](../gibbs-conditional-distributions/gibbs-conditional.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)

## Sources

- D. Ruelle, *Thermodynamic Formalism*, 2nd ed., Cambridge University Press (2004), Chapters 1, 2, and 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511617546).
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., De Gruyter Studies in Mathematics 9, de Gruyter (2011), Chapters 8 and 15, [De Gruyter](https://doi.org/10.1515/9783110250329).
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
