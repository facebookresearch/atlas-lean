# Chandrasekhar–Friedman–Schutz gravitational-wave instability theorem

Gravitational radiation reaction destabilizes rotating stars: a non-axisymmetric oscillation with positive rotating-frame canonical energy and nonzero coupling to radiation that moves backward relative to the star but forward relative to distant observers radiates positive angular momentum while carrying negative angular momentum in the rotating frame, so radiation makes it grow. Chandrasekhar found this for Maclaurin spheroids, and Friedman and Schutz proved that every rotating perfect-fluid star has perturbations of negative canonical energy.

Setting: Consider a Newtonian perfect-fluid star rotating uniformly with angular velocity $\Omega>0$ about the $z$-axis, and linear Lagrangian perturbations with dependence $e^{i(m\varphi-\omega t)}$ for integers $m\ge1$ and real frequency $\omega$ in the inertial frame. The frequency in the rotating frame is $\omega_r=\omega-m\Omega$. The canonical energy $E_c[\xi]$ is the conserved quadratic energy of perturbations in the absence of dissipation. Radiation reaction is included through the radiation-reaction force of the leading nonzero radiating multipole of the mode considered.

**Theorem (Chandrasekhar 1970; Friedman–Schutz 1978).**

1. For homogeneous Maclaurin spheroids with gravitational radiation reaction, the $m=2$ bar mode is neutral at eccentricity $e_J\approx0.8127$, the point where the Jacobi and Dedekind sequences bifurcate. For $e_J<e<e_{\rm dyn}$ it grows on the radiation-reaction time scale, where $e_{\rm dyn}\approx0.9529$ is the onset of dynamical bar instability; beyond $e_{\rm dyn}$ it grows without radiation reaction. The value $e_J$ belongs to $m=2$ and is not a threshold for all $m$ (item 4).
2. Under radiation reaction the canonical energy of a perturbation is nonincreasing in time, so a perturbation with $E_c<0$ cannot decay to zero. This alone does not make it grow: growth requires that the perturbation couples to the radiation, so that $E_c$ decreases.
3. For a normal mode the canonical energy and canonical angular momentum satisfy $E_c=(\omega/m)J_c$, and the rotating-frame canonical energy is $E_c-\Omega J_c=(\omega_r/m)J_c$. Hence a mode with positive rotating-frame canonical energy that satisfies $\omega(\omega-m\Omega)<0$, that is $0< \omega/m< \Omega$ for $\omega>0$, so that it is retrograde in the rotating frame and prograde in the inertial frame, has $E_c<0$ and, if it couples to the radiation, is driven unstable by radiation reaction.
4. For every rotating Newtonian perfect-fluid star such negative-energy perturbations exist for all sufficiently large $m$; from those that couple to the radiation, Friedman and Schutz conclude that every rotating perfect-fluid star is secularly unstable to gravitational radiation in the absence of viscosity.

## Depends on

- [Maclaurin–Jacobi–Dedekind bifurcation theorem for rotating fluid ellipsoids](maclaurin-jacobi-dedekind-ellipsoids.md)

## Proof depends on

- [Maclaurin–Jacobi–Dedekind bifurcation theorem for rotating fluid ellipsoids](maclaurin-jacobi-dedekind-ellipsoids.md)

## Expansion

1. Write the linearized Euler–Poisson system for Lagrangian displacements of a rotating barotropic star.
2. Define the symplectic product and the canonical energy and angular momentum of perturbations, and prove their conservation without dissipation.
3. Add the radiation-reaction force and prove that $E_c$ and the canonical angular momentum change at rates fixed by the radiated multipole power.
4. Show that for a normal mode $E_c=(\omega/m)J_c$ and $E_c-\Omega J_c=(\omega_r/m)J_c$, so that when the rotating-frame canonical energy is positive, $E_c$ has the sign of $\omega(\omega-m\Omega)$, giving the instability criterion.
5. Using the WKB limit of large $m$, construct perturbations with $0< \omega/m< \Omega$ for any $\Omega>0$.
6. For Maclaurin spheroids of density $\rho$, compute the bar-mode frequencies $\omega=\Omega\pm\sqrt{4\pi G\rho B_{11}-\Omega^2}$ in the inertial frame, with the index symbol $B_{11}$ of the [ellipsoid page](maclaurin-jacobi-dedekind-ellipsoids.md). Locate the zero of the lower one, $\Omega^2=2\pi G\rho B_{11}$, at the Dedekind bifurcation point $e_J\approx0.8127$, and the point $\Omega^2=4\pi G\rho B_{11}$ beyond which the two are not real at $e_{\rm dyn}\approx0.9529$.

## Sources

- S. Chandrasekhar, "Solutions of two problems in the theory of gravitational radiation," Physical Review Letters 24 (1970), 611. DOI: 10.1103/PhysRevLett.24.611. Radiation-reaction instability of Maclaurin spheroids.
- J. L. Friedman and B. F. Schutz, "Secular instability of rotating Newtonian stars," The Astrophysical Journal 222 (1978), 281–296. DOI: 10.1086/156143. Canonical energy criterion and generic instability of rotating stars.
- S. Chandrasekhar, Ellipsoidal Figures of Equilibrium, Yale University Press, 1969. ISBN 978-0-300-01116-6. Chapter "The Maclaurin spheroids" (bifurcation at $e=0.8127$ and secular instability).
