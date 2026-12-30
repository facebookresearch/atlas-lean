# Jet contraction in the uniform wall pressure approximation

Take a vessel containing an inviscid liquid of constant density $\rho>0$. Neglect body forces and measure pressure relative to the exterior. With a plane plate of area $S>0$ closing the orifice, the uniform excess pressure $P>0$ exerts zero net force on the closed vessel.

Remove the plate and model the discharge as steady, keeping the wall pressure at $P$. Let $e$ be the outward unit normal of the removed plate and take it as the axial direction. Use a fixed compact control volume $V$ containing the reservoir liquid and extending through the jet to the vena contracta. The fixed walls are impermeable. The jet's free sides are material surfaces at zero gauge pressure, with no flow across them.

For velocity $u$ and gauge pressure $p$, assume that the total outward flux of axial momentum, including the pressure contribution, vanishes. With $n$ the outward unit normal and $dA$ the area element on the boundary $\partial V$, this means

$$
\int_{\partial V}\bigl[\rho(u\cdot e)(u\cdot n)+p(e\cdot n)\bigr]\,dA=0.
$$

Neglect any contribution from replenishing the liquid beyond the reference pressure load: no additional axial force or incoming axial momentum flux. The reservoir far from the opening is effectively at rest at excess pressure $P$.

Take the jet at its vena contracta to be a uniform axial stream of area $S'>0$ at zero excess pressure, carrying the reservoir's Bernoulli head $P/\rho$. In this model the contraction coefficient satisfies

$$
C_c=\frac{S'}{S}=\frac12.
$$

## Depends on

- [Coefficient of contraction of a liquid jet](jet-contraction-coefficient.md)

## Proof depends on

- [Normal force from a uniform pressure](../../classical-mechanics/rigid-bodies-and-mechanisms/statics-of-force-systems/pressure-force-val.md)
- [Coordinate of the mass flow rate](../../quantities-and-measurement/engineering-isq-dimensions-and-unit-conversions/mass-flow-rate-val.md)

## Remarks

The source's claims beyond the statement above. Lamb applies this approximation to a short cylindrical mouthpiece protruding into the vessel. He explains that a drop in wall pressure near an ordinary opening generally raises the ratio above one half, but notes that a diverging conical mouthpiece projecting into the vessel can give less than one half relative to its inner opening (Art. 24, p. 25, first two paragraphs and footnote).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 9, (1) and (3), pp. 6–7; Art. 10a, (1), p. 10; Art. 24, surface pressure before (2), p. 23, (4)–(5), p. 24 and the comparison on p. 25.
