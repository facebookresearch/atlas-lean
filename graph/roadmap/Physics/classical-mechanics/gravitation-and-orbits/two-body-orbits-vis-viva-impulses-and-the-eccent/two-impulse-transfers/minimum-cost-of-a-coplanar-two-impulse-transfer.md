# Minimum cost of a coplanar two-impulse transfer

Fix a gravitational parameter $\mu>0$ and concentric coplanar circular orbits of radii $0<r_1<r_2$ with the same sense of revolution. Among all collision-free planar Kepler coasts from the inner circle to the outer one, with one velocity impulse at each end, the least sum of the two impulse magnitudes is

$$
\Delta v_H=\sqrt{\frac{\mu}{r_1}}\left(\sqrt{\frac{2r_2}{r_1+r_2}}-1\right)
+\sqrt{\frac{\mu}{r_2}}\left(1-\sqrt{\frac{2r_1}{r_1+r_2}}\right).
$$

Both endpoint phases and the positive flight time are free. The lower bound holds for arbitrary directions of the two impulses, including transfers with zero or positive coast energy. A Hohmann transfer attains the bound with two prograde tangential impulses separated by half a period of the transfer ellipse.

## Remarks

The source's claims beyond the statement above. For sufficiently large $r_2/r_1$, a three-impulse transfer using two ellipses with a common apoapsis beyond the outer circle can cost less. See [Widnall and Peraire, pp. 5–6, and Avendaño et al., §1](README.md#sources).

## Depends on

- [Two-impulse cost between coplanar circles](two-impulse-cost-between-coplanar-circles.md)
- [Geometry of a Hohmann transfer](hohmann-transfer-geometry.md)

## Proof depends on

- [Endpoint velocities and cost of a planar transfer](coast-endpoints-and-normalized-impulse-cost.md)
- [Minimum of the normalized two-impulse cost](minimum-of-the-normalized-two-impulse-cost.md) with $R=r_2/r_1$ and velocity unit $\sqrt{\mu/r_1}$.
- [Joining the circular motions to a half ellipse](joining-the-circles-to-a-half-ellipse.md)

## Related topics

- [Mission resource ledgers and burn costs](../../../flight-and-spaceflight/mission-resource-ledgers-and-burn-costs/README.md)

## Sources

- [Xie, Zhang and Xu, §II, Theorem II.1 and (23)–(24), and Widnall and Peraire, Lecture L17, pp. 2–3](README.md#sources)
