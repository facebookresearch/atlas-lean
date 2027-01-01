# Conformal consistency of wrapped disk Floer data

**Definition (Abouzaid, Definition 4.2, p. 206).** On a disk $S$ with fixed strip-like ends, write $(\rho_S,\alpha_S,H_S,I_S)$ for the boundary scaling function, one-form, Hamiltonian family, and almost complex structure family of a quadratic Floer datum. Two such choices are conformally equivalent if they differ by a change of the following form for a single $C>0$, where $\psi^C$ is Liouville flow at time $\log C$:

$$
(\rho_S,\alpha_S,H_S,I_S)
\longmapsto
\left(C\rho_S,C\alpha_S,\frac{H_S\circ\psi^C}{C^2},(\psi^C)^*I_S\right).
$$

Fix a consistent universal choice of strip-like ends. Write $\overline{\mathcal R}_d$ for the compactified moduli space of disks with one output and $d\ge 2$ inputs. For a disk in a $k$-nodal boundary stratum $\sigma$, choose one gluing parameter $R_e$ at each node $e$. For finite $R_e$, remove $(-\infty,-R_e]\times[0,1]$ from the negative end and $[R_e,\infty)\times[0,1]$ from the positive end at that node. Glue the complements across the cuts by matching the transverse coordinate $t$ and translating the longitudinal strip coordinate $s$. The value $R_e=\infty$ leaves the node unglued. Performing these gluings at all nodes gives a chart $(0,\infty]^k\times\sigma\to\overline{\mathcal R}_d$ near $\sigma$ (Abouzaid, §4.1, p. 205, equation (4.1)).

A universal family assigns Floer data smoothly over these compactified moduli spaces. It is **conformally consistent** if, on a nodal disk, the datum on each component $v$ is the datum assigned to that component as a disk in its own right, conformally rescaled by a constant $C_v>0$. For every node $e$ joining components $v$ and $v'$, the constants must satisfy $C_v w_{v,e}=C_{v'}w_{v',e}$, where $w_{v,e}$ and $w_{v',e}$ are the original weights at the two ends being joined. The rescaled boundary functions $\rho_S$ agree near the cuts because their constant values there are these equal rescaled weights. The end forms, Hamiltonians, and almost complex structures also match because their strip-coordinate expressions depend on the same rescaled weight. In the gluing chart the universal family must agree to infinite order along the boundary stratum with the datum obtained by gluing these conformally rescaled component data.

## Depends on

- [Floer data on a wrapped disk](floer-data-on-a-wrapped-disk.md)
- [Moduli of boundary-marked disks and consistent strip-like ends](moduli-of-boundary-marked-disks-and-strip-like-ends.md)

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §4.1 (p. 205, Definition 4.1, equation (4.1), and the conformal change of data; p. 206, Definition 4.2 and Figure 2), [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
