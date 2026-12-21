# Equal displacement, different centers of gravity

The same payload can sit at two different heights without changing the amount of water needed for flotation. The vertical first moment, unlike the total mass, distinguishes the loadings.

Let a rigid watertight hull of mass $M>0$ carry a payload of mass $m>0$. In the same hull-fixed frame the hull's center of mass has height $z_h$; the payload's center of mass has height $z_a$ in loading A and $z_b\ne z_a$ in loading B. Nothing else changes in the mass distribution. For each loading assume an upright, level, freely floating equilibrium in still water of the same uniform density $\rho>0$ and uniform downward gravity of magnitude $g>0$. Weight and hydrostatic buoyancy are the only forces. Let $V_j$ be the submerged exterior volume and $z_{G,j}$ the height of the combined center of gravity in loading $j$, measured from the same datum. Then

$$
V_A=V_B=\frac{M+m}{\rho},\qquad z_{G,B}-z_{G,A}=\frac{m}{M+m}(z_b-z_a)\ne 0.
$$

## Two calculations with different inputs

**Volume.** The two loading records have equal total mass $M+m$. Apply [the displacement balance](displacement-change-between-loadings.md) in each floating state: the upward buoyancy is $\rho g V_j$, the weight magnitude is $(M+m)g$, and the two magnitudes are equal by vertical force balance. Cancel $g$ and divide by $\rho$. Neither the equilibrium's existence nor its stability is a consequence of this calculation.

**Height.** A component with mass $m_i$ and center height $z_i$ contributes $m_i z_i$ to the first moment: split the mass-weighted center formula over the components. The records in this case are the hull entry $(M,z_h)$ followed by $(m,z_a)$ or $(m,z_b)$. Apply [the height-change identity](loading-record-relocation.md) with hull offset zero and payload offset $z_b-z_a$. In uniform gravity the center of mass is the center of gravity. This step needs no buoyancy law. If the payload mass were zero, its recorded height would make no difference; that is why the nonzero-shift conclusion requires a positive payload mass.

## Worked comparison: a toy ferry

These are **illustrative inputs**, not observations. A level rectangular box is 40 cm long, 20 cm wide and 12 cm high. It is symmetric fore-and-aft and side-to-side. Take $\rho=1.00$ kg/L. The 2.40 kg empty hull has its center 4 cm above the bottom. The 0.80 kg payload's center is 2 or 10 cm above the bottom; both centers stay on the central vertical through the waterplane. In the upright configurations the lines of action of weight and buoyancy coincide.

| Loading | Record (kg at cm) | Total mass (kg) | First moment about the bottom (kg·cm) | Displaced volume (L) | Draft (cm) | Center of gravity above bottom (cm) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Empty | 2.40 at 4 | 2.40 | 9.60 | 2.40 | 3.00 | 4.00 |
| A: low payload | 2.40 at 4; 0.80 at 2 | 3.20 | 11.20 | 3.20 | 4.00 | 3.50 |
| B: high payload | 2.40 at 4; 0.80 at 10 | 3.20 | 17.60 | 3.20 | 4.00 | 5.50 |

**Empty to A:** the extra 0.80 kg displaces another 0.80 L. Spreading 800 cm³ over the 800 cm² waterplane increases the draft by 1 cm. The 3 cm empty draft and both 4 cm loaded drafts lie below the 12 cm top, within the range of the box formula. **A to B:** the first moment increases by $0.80\times8=6.40$ kg·cm at unchanged mass, so the center rises by $6.40/3.20=2$ cm with no displacement change. A datum 4 cm above the bottom instead gives signed center heights of 0, −0.50 and 1.50 cm; the A-to-B difference is still 2 cm. These balances alone say nothing about seaworthiness.

## Depends on

- [Displacement change between loadings](displacement-change-between-loadings.md)
- [Centre of mass](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Proof depends on

- [Displacement change between loadings](displacement-change-between-loadings.md)
- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)
- [How height changes move the loaded center of mass](loading-record-relocation.md)
- [Centre of mass](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§9.6, “Center of Mass,” Eqs. (9.19), (9.29) and (9.32)](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass), for the finite sums and the vertical coordinate, and [§12.1, “Conditions for Static Equilibrium”](https://openstax.org/books/university-physics-volume-1/pages/12-1-conditions-for-static-equilibrium), for equality of the centers of gravity and mass in uniform gravity.
- R. Fitzpatrick, *Fluid Mechanics*, [“Equilibrium of Floating Bodies,” Eqs. (2.14)–(2.15) and the following force and torque balances](https://farside.ph.utexas.edu/teaching/336L/Fluidhtml/node27.html), for equal weights and the common vertical line of action.
