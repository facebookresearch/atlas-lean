# Joining the circular motions to a half ellipse

For every gravitational parameter $\mu>0$ and pair of radii $0<r_1<r_2$, there exists a Hohmann transfer between concentric coplanar circular orbits of radii $r_1,r_2$ in either chosen common sense of revolution.

More precisely, let $t_1<t_2$ be its impulse times and $p_1,p_2$ its apsidal positions relative to the center. Write $f_i$ for the unit prograde tangent at $p_i$ and $c_i=\sqrt{\mu/r_i}$ for the circular speed. For $i=1,2$, the circular position at time $t\in\mathbb R$ with angular speed $\omega_i=c_i/r_i$ and the required phase is

$$
q_i(t)=p_i\cos\bigl(\omega_i(t-t_i)\bigr)
       +r_i f_i\sin\bigl(\omega_i(t-t_i)\bigr).
$$

The inner motion up to $t_1$ and the outer motion from $t_2$ onward meet the ellipse at the same positions $p_i$, with circular velocities $c_i f_i$. The velocities on the coast side of the two joins are

$$
v_1=c_1\sqrt{\frac{2r_2}{r_1+r_2}}\,f_1,\qquad
v_2=c_2\sqrt{\frac{2r_1}{r_1+r_2}}\,f_2.
$$

The two jumps are $v_1-c_1f_1=d_1f_1$ and $c_2f_2-v_2=d_2f_2$, where

$$
d_1=c_1\left(\sqrt{\frac{2r_2}{r_1+r_2}}-1\right)>0,\qquad
d_2=c_2\left(1-\sqrt{\frac{2r_1}{r_1+r_2}}\right)>0.
$$

The cost is $d_1+d_2$. The endpoint velocities above belong to the separate unforced motions. The joined path has a velocity jump at each endpoint of the coast.

## Depends on

- [Geometry of a Hohmann transfer](hohmann-transfer-geometry.md)
- [Premises of a circular orbit in the orbit plane](../is-circular-orbit.md)
- [Two-impulse cost between coplanar circles](two-impulse-cost-between-coplanar-circles.md)

## Proof depends on

- [Apsidal radii and conic parameters for bound Kepler motion](apsidal-radii-and-conic-parameters-for-bound-kepler-motion.md): existence for the prescribed radii.
- [Speeds and elapsed time between successive Kepler apses](speeds-and-elapsed-time-between-successive-kepler-apses.md): the coast velocities and flight time.
- [Speed on a circular orbit](../norm-vel-sq.md)
- [Vis-viva after a tangential impulse](../vis-viva-tangential-impulse.md) applies to the first jump because the transfer ellipse has negative energy.

## Sources

- [Widnall and Peraire, Lecture L17, pp. 2–3, (1)–(2) and the following impulse formulas](README.md#sources)
