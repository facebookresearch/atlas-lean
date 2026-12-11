# Displacement change between loadings

If a model vessel floats freely at rest before and after a mass is added, how much more water must it displace? The answer depends on the added mass and the water density, not on the hull having vertical sides.

Consider two floating equilibria of the same rigid watertight body. In both, the water is at rest with the same uniform density $\rho>0$, gravity is uniform with magnitude $g>0$, and the only forces on the loaded body are its weight and the water's hydrostatic buoyancy (neglect air buoyancy and surface tension). Let $M_0,M_1>0$ be the total masses and $V_0,V_1$ the submerged exterior volumes, taken at the actual orientation and waterline of each state. If the net change in carried mass is $\Delta m=M_1-M_0$ (the rest of the body is unchanged), then

$$
\rho V_j=M_j\quad(j=0,1),\qquad V_1-V_0=\frac{\Delta m}{\rho}.
$$

In particular, adding a mass $m>0$ requires an additional volume $m/\rho$, whereas redistributing existing mass without adding any leaves the displaced volume unchanged.

## Why it works

Archimedes' principle gives an upward force $\rho g V_j$ in state $j$, and vertical force balance equates this with $M_j g$. Cancel $g$, subtract the two balances, and divide by $\rho$. This argument is conditional on both floating states existing. It does not assert that an arbitrary added load admits a second equilibrium or that the body keeps the same draft or orientation. For a rectangular box the [prism pressure-force calculation](../buoyancy-force.md) accounts for the vertical buoyancy directly.

**Where the inference fails.** If a support carries the added weight, its upward force enters the second balance. The body can then keep the same submerged volume despite gaining mass. Nor is a mass difference divided by one density justified when the two uniform water densities differ.

## Depends on

- [Displaced volume as a function of draft](displacement-volume-curve.md)

## Proof depends on

None.

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§14.4, “Archimedes’ Principle and Buoyancy”](https://openstax.org/books/university-physics-volume-1/pages/14-4-archimedes-principle-and-buoyancy), for buoyant force equal to the displaced fluid's weight.
- R. Fitzpatrick, *Fluid Mechanics*, [“Equilibrium of Floating Bodies,” Eqs. (2.14)–(2.15) and the following force balance](https://farside.ph.utexas.edu/teaching/336L/Fluidhtml/node27.html), for equality of the body's and displaced water's weights in a free floating equilibrium. The difference formula is the subtraction of this balance for two loadings.
