# Bahcall–Wolf r^(-7/4) equilibrium stellar cusp theorem

Around a massive black hole, two-body relaxation drives a population of equal-mass stars toward a steady distribution in which the phase-space density grows as the quarter power of the binding energy. The corresponding density cusp falls off as $r^{-7/4}$, and the number of stars per unit energy as $|E|^{-9/4}$.

Setting: A point mass $M_\bullet$ dominates the potential inside its radius of influence, so $\Phi=-GM_\bullet/r$. Stars of equal mass $m\ll M_\bullet$ have a spherically symmetric, isotropic distribution function $f(\mathcal E)$ of the binding energy $\mathcal E=GM_\bullet/r-\frac12v^2>0$. Its evolution is governed by the orbit-averaged isotropic Fokker–Planck equation in energy with diffusion coefficients produced by two-body encounters among the stars themselves, written in flux form $\partial N/\partial t=-\partial\mathcal F/\partial\mathcal E$, where $N(\mathcal E)$ is the number of stars per unit energy and $\mathcal F$ is the flux of stars in energy space (the particle flux). Stars are removed at a large binding energy (tidal disruption or capture), and $f$ is matched at small binding energy to the surrounding isothermal cluster.

**Theorem (Bahcall–Wolf 1976; item 3 is a numerical observation, not a theorem).**

1. For $p>-1$ and a power law $f=K\mathcal E^{p}$ in the Kepler potential, the density is $\rho\propto r^{-(3/2+p)}$ and $N(\mathcal E)\propto\mathcal E^{p-5/2}$.
2. The power law $f\propto\mathcal E^{1/4}$ makes the orbit-averaged particle flux $\mathcal F$ vanish, while the flux of energy carried by the stars is a nonzero constant, so it is a steady solution of the Fokker–Planck equation away from the boundaries; its density is $\rho\propto r^{-7/4}$ and $N(\mathcal E)\propto\mathcal E^{-9/4}$.
3. With the boundary conditions above, Bahcall and Wolf's numerical solutions approach, after a few relaxation times, an approximate steady state with an interior profile close to $f\propto\mathcal E^{1/4}$ between the matching energy and the removal energy; the residual flux of stars into the black hole is small compared to the dimensional estimate from the relaxation time.

## Depends on

- [Chandrasekhar's dynamical friction theorem](chandrasekhar-dynamical-friction.md)
- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)

## Proof depends on

- [Chandrasekhar's dynamical friction theorem](chandrasekhar-dynamical-friction.md)

## Expansion

1. Compute the density of states $g(\mathcal E)\propto\mathcal E^{-5/2}$ in a Kepler potential and the density $\rho(r)=4\pi m\int_0^{\sqrt{2\Psi}}f(\Psi-\frac12v^2)v^2\,dv$ for a power law, giving $\rho\propto r^{-(3/2+p)}$.
2. Derive the isotropic, orbit-averaged diffusion coefficients in energy from the two-body velocity-diffusion coefficients that also yield dynamical friction.
3. Write the particle flux as a double integral over $f(\mathcal E)$ and $f(\mathcal E')$ and evaluate it on power laws.
4. Show that the flux vanishes for $p=1/4$, and contrast it with the constant-flux dimensional estimate.
5. Solve the boundary-value and time-dependent problems numerically, as Bahcall and Wolf did, to confirm convergence to the $\mathcal E^{1/4}$ profile.

## Sources

- J. N. Bahcall and R. A. Wolf, "Star distribution around a massive black hole in a globular cluster," The Astrophysical Journal 209 (1976), 214–232. DOI: 10.1086/154711.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 7.4 "The Fokker–Planck approximation" and Section 7.5 "The evolution of spherical stellar systems" (stellar systems with a central black hole).
