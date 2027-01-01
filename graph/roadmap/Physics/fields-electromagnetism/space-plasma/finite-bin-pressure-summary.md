# Pressure summary of finite velocity bins

A finite velocity distribution can be represented by one velocity and one number-density weight per bin. Its summary keeps the total density, the bulk velocity and the unnormalized centered second moment. It distinguishes a population moving at one velocity from no particles at all.

Fix a species of mass $m>0$ at one position and time. An input is a finite list of pairs $(v_a,w_a)$ with $v_a\in\mathbb R^3$ and finite real $w_a\geq 0$. A weight is the number density assigned to that bin, including any velocity-cell volume factor; a value of the distribution function at the bin center alone is not a weight. Repeated velocities are allowed. Write $W=\sum_a w_a$.

If $W=0$, the summary is the distinguished **empty** state, with no mean. If $W>0$, it is $(W,u,S)$ where, for Cartesian indices $i,j$,

$$
u=\frac{\sum_a w_a v_a}{W},\qquad S_{ij}=\sum_a w_a(v_{a,i}-u_i)(v_{a,j}-u_j).
$$

Here $S$ is a sum, **not** divided by $W$ or by a sample-size correction. The particle flux is $Wu$, and the pressure tensor of this discrete model is $mS$. In particular a single positive bin has a mean but has zero pressure. These formulas are exact for the atomic velocity distribution $\sum_a w_a\delta_{v_a}$; using it to approximate a continuous distribution is a separate modeling choice.

## Background

None.

Proof prerequisites:

None.

## Expansion

Compare the [continuous velocity moments](species-velocity-moments.md): integrating a function of velocity against an atom multiplies its value there by the atom's weight. An atom need not have a density with respect to Lebesgue measure, so the finite list is not an instance of a velocity-density *function*.

## Sources

- Philippe Pébay, Timothy B. Terriberry, Hemanth Kolla and Janine Bennett, *Numerically stable, scalable formulas for parallel and online computation of higher-order multivariate central moments with arbitrary weights*, Computational Statistics 31 (2016). See the [open manuscript](https://www.osti.gov/servlets/purl/1427275): the multivariate sum (3.14), with the nonnegative weights, total weight and weighted centering of §3.3, Eqs. (3.23)–(3.25). Section and equation numbers are those of the manuscript. The empty convention avoids division by zero.
- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.6), (4.11)–(4.12) for particle flux and mass-weighted pressure.
