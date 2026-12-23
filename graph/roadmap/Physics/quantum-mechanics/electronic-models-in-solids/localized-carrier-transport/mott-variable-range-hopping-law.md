# Mott variable-range hopping law

In the three-dimensional hopping model, let $\xi>0$ be the localization length, $N>0$ the
constant density of states near the Fermi energy (no Coulomb gap), and $k>0$ the Boltzmann
constant. Take any real conductance scale $G^\ast$ in a fixed unit. For a hop of radius $R>0$
at temperature $T>0$, the energy spacing $W$ and the dimensionless hop factor $h$ are

$$
W(R)=\frac{3}{4\pi R^3N},\qquad
h(R,T)=\exp\!\left(-\frac{2R}{\xi}\right)\exp\!\left(-\frac{W(R)}{kT}\right).
$$

There are positive numerical constants $c_R,c_T$, independent of all these parameters, such
that for every choice of $\xi,N,k,G^\ast$ as above there is a characteristic temperature
$T_0>0$ satisfying

$$
kT_0=\frac{c_T}{N\xi^3}.
$$

For every $T>0$ there is a radius $\bar R>0$ such that $h(R,T)\le h(\bar R,T)$ for every
$R>0$, and

$$
\bar R=c_R\left(\frac{\xi}{NkT}\right)^{1/4},\qquad
G^\ast h(\bar R,T)=G^\ast\exp\!\left[-\left(\frac{T_0}{T}\right)^{1/4}\right].
$$

The fourth roots are real. The maximum is for the hop factor, not for its product with an
arbitrary scale. The equality gives the model conductance in the chosen unit. It does not
require measured conductance in a disordered material to follow this low-temperature estimate.

## Sources

- P. A. Lee, *8.512 Theory of Solids II* (MIT OpenCourseWare, Spring 2009), Lecture 8 "Mott's Variable Range Hopping",
  pp. 1–2, Eqs. (5)–(9): the hop conductance $\propto e^{-W/kT}e^{-2R/\xi}$ (5), the spacing $W = 3/(4\pi R^3N(0))$ (6), the
  optimal hop (7), $G \approx e^{-(T_0/T)^{1/4}}$ (8) and $kT_0 = 1/(N(0)\xi^3)$ (9),
  [lecture notes PDF](https://ocw.mit.edu/courses/8-512-theory-of-solids-ii-spring-2009/9466f80d96d2a7c69af5e72b69d78539_MIT8_512s09_lec08.pdf).
