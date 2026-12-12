# Unpolarized Klein–Nishina differential cross section

For a photon scattering from a free electron initially at rest, the tree-level angular distribution depends on the recoil as well as on the scattering angle. Kinematics fixes the outgoing energy at that angle; it does not fix the rate.

**Definition.** Work in rationalized natural units $\hbar=c=1$. Let $m>0$ be the electron mass, $e$ its charge coupling, $\alpha=e^2/(4\pi)$ and $r_e=\alpha/m$. Let $\omega>0$ be the incident photon energy and $0\leq\theta\leq\pi$ the angle between the incident and outgoing photons in the electron rest frame. The [Compton energy relation](../../quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) gives the outgoing-to-incoming energy ratio

$$
R=\frac{\omega'}{\omega}=\frac{1}{1+(\omega/m)(1-\cos\theta)}.
$$

The **Klein–Nishina differential cross section**, per electron and per unit outgoing photon solid angle, is

$$
\frac{d\sigma_{\rm tree}}{d\Omega}=\frac{r_e^2}{2}R^2\left(R+\frac{1}{R}-\sin^2\theta\right).
$$

This spinor-QED prediction averages over the two incoming spin states and two incoming photon polarizations and sums over the final spins and physical polarizations. It is the square of the **sum** of the two amplitudes, with the incident flux and two-body phase space included. Axial symmetry gives $d\sigma/d\mu=2\pi\,d\sigma/d\Omega$ for the density in $\mu=\cos\theta$. A cross section has units of area; it is not itself the probability of a detector count.

## Recoil and the low-energy limit

At $\omega=m$ and $\theta=\pi/2$, the photon leaves with $R=1/2$. The bracket is $1/2+2-1=3/2$, so $d\sigma_{\rm tree}/d\Omega=3r_e^2/16$. By contrast, at fixed angle as $\omega/m\to0$ from above, $R\to1$ and the expression tends to the Thomson distribution $r_e^2(1+\cos^2\theta)/2$. At a right angle that is $r_e^2/2$. The limit is taken **after** evaluating the cross section for positive energy; setting the photon momentum to zero in a propagator is not a low-energy calculation.

The formula describes a free target at leading order. Binding effects and detector acceptance are separate from this angular law, as are radiative corrections.

## Depends on

- [Compton scattering energy relation](../../quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md)

## Proof depends on

- [Compton scattering energy relation](../../quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) (for the recoil substitution and limit).

## Sources

- [OpenMC 0.15.2, *Physics Methods*, §6.1.2, “Incoherent (Compton) Scattering”](https://docs.openmc.org/en/v0.15.2/methods/photon_physics.html#incoherent-compton-scattering), Eqs. (11)–(12): the free-electron angular law in $\mu$ and its energy ratio; the text following (12) gives the Thomson limit and distinguishes bound electrons.
- [D. Millar, *A Calculation of the Differential Cross Section for Compton Scattering in Tree-Level Quantum Electrodynamics*](https://www.personal.soton.ac.uk/ab1u06/teaching/qft/qft1/christmas_problems/2014/XmasProb_DMillar.pdf), §2.1, Eqs. (2.1)–(2.5) (two amplitudes and interference); §2.2.1, Eq. (2.14) (initial averages and final sums); §3.3, Eqs. (3.20)–(3.21) (laboratory-frame result).
