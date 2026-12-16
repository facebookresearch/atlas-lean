# Bulk and centered parts of momentum flux

A species carries momentum both in its bulk flow and in the spread of velocities around that flow. The uncentered second moment includes both contributions, even when the pressure is anisotropic.

Let $f$ be a nonnegative measurable velocity density on $\mathbb R^3$ with positive finite number density and finite second moment. Let $m>0$, and take $n$, $u$ and $P$ as defined in [Velocity moments of a plasma species](species-velocity-moments.md). Define the raw momentum-flux tensor by $T_{ij}=m\int v_i v_j f(v)\,d^3v$. Then for every pair of Cartesian indices $i,j$,

$$
T_{ij}=m n u_i u_j+P_{ij}.
$$

This is an identity for all nine entries, not just for the trace. It requires no equilibrium distribution, isotropy or fluid closure.

## Sources

- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.9), (4.11)–(4.12) and (4.17). His uppercase stress tensor is $T$ here, and his centered pressure tensor is $P$.
