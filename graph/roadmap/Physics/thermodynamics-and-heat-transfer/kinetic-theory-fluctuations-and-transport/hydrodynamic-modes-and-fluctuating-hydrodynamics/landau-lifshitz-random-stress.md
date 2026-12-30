# Landau–Lifshitz random stress

In a three-dimensional periodic box $\Omega$ of fixed volume, consider a fluid at thermal equilibrium. Adopt the fluctuating stress model used by Deng et al. for an electrolyte solution. Let $T>0$ be the uniform absolute temperature, $k_B>0$ the Boltzmann constant, and $\eta>0$ and $\zeta\ge 0$ the constant shear and bulk viscosities, respectively.

The random contribution to the momentum balance is $+\nabla\cdot\Sigma$, where $\Sigma$ is a centred Gaussian tensor noise. For indices $i,j,k,l\in\{1,2,3\}$ its covariance is prescribed by

$$
\begin{aligned}
C_{ijkl}&=\eta(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})
          +\left(\zeta-\frac{2\eta}{3}\right)\delta_{ij}\delta_{kl},\\
\mathbb E[\Sigma_{ij}(x,t)\Sigma_{kl}(y,s)]
  &=2k_B T\, C_{ijkl}\,\delta_\Omega(x-y)\,\delta(t-s).
\end{aligned}
$$

Here $\mathbb E$ denotes expectation and $\delta_{ij}$ the Kronecker symbol. The positions are $x,y\in\Omega$ and the times are $t,s\in\mathbb R$. The Dirac deltas express whiteness in space and time, with the spatial delta taken periodically. This is a distributional prescription, not a pointwise variance: the components act linearly on smooth real tests periodic in space and compactly supported in time. Any finite collection of the resulting random variables is jointly Gaussian with mean zero. For tests $f,g$ the covariance prescription means

$$
\mathbb E[\Sigma_{ij}(f)\Sigma_{kl}(g)]
=2k_B T\,C_{ijkl}\int_{\mathbb R}\int_\Omega f(x,t)g(x,t)\,dx\,dt.
$$

## Depends on

- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): the joint laws of tested components.
- [Delta distribution](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/delta-distribution.md): evaluation at coincident arguments.
- [Distributional differentiation](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md): spatial derivatives in the divergence.

## Proof depends on

None.

## Sources

- M. Deng, F. Tushar, L. Bravo, A. Ghoshal, G. Karniadakis and Z. Li, [*Theory and simulation of electrokinetic fluctuations in electrolyte solutions at the mesoscale*](https://par.nsf.gov/servlets/purl/10328419), *J. Fluid Mech.* **942** (2022), A29, §1, p. 2, and §2.1, (2.2b)–(2.3), pp. 3–4. Only the stress law is specified here: $\Sigma$ denotes their $\delta\Pi$, separate from the electric force in their electrolyte model. The test integral spells out the two deltas in (2.3).
- F. Balboa Usabiaga et al., [*Staggered Schemes for Fluctuating Hydrodynamics*](https://ccse.lbl.gov/Publications/bell/FluctHydroStaggered.pdf), *Multiscale Modeling & Simulation* **10** (2012), §2, p. 1373 (Landau–Lifshitz model) and p. 1374, (9)–(10), (12) and the discussion below (Gaussian white forcing and distributional interpretation).
