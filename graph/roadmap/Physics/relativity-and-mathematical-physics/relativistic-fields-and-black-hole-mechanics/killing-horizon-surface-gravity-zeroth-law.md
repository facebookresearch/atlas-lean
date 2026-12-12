# Surface gravity of a Killing horizon and the zeroth law

**Theorem.** The surface gravity $\kappa$ of a Killing horizon, defined by $\chi^b\nabla_b\chi^a = \kappa\chi^a$, is constant along each null generator; it is constant on each null hypersurface of a bifurcate Killing horizon (Kay–Wald), and, by the zeroth law of black-hole mechanics, on every connected Killing horizon when Einstein's equation holds with matter obeying the dominant energy condition.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ and signature $(-, +, \dots, +)$ with Levi-Civita connection $\nabla$, and $\chi$ is a Killing vector field. A **Killing horizon** of $\chi$ is a smooth embedded null hypersurface $N \subset M$ such that $\chi$ vanishes nowhere on $N$ and is normal to $N$ at every point of $N$; then $\chi$ is null and tangent to $N$, and its integral curves on $N$ are reparametrized null generators of $N$. Since $\chi^b\chi_b = 0$ on $N$, the gradient $\nabla_a(\chi^b\chi_b)$ is normal to $N$, so there is a unique function $\kappa : N \to \mathbb{R}$, the **surface gravity**, with

$$
\nabla_a(\chi^b \chi_b) = -2\kappa\, \chi_a, \qquad \text{equivalently} \qquad \chi^b \nabla_b \chi^a = \kappa\, \chi^a \quad \text{on } N .
$$

Rescaling $\chi$ by a constant $c \neq 0$ multiplies $\kappa$ by $c$.

1. (Along generators.) $\chi^a \nabla_a \kappa = 0$ on $N$, and $\kappa^2 = -\tfrac12 (\nabla_a\chi_b)(\nabla^a\chi^b)$ on $N$.
2. (Bifurcate horizons.) Let $N_1, N_2$ be null hypersurfaces meeting transversally in a smooth spacelike surface $S$ of codimension two, with $\chi = 0$ on $S$, such that $N_i \setminus S$ is a Killing horizon of $\chi$ for $i = 1, 2$. Then $\kappa$ is constant on each connected component of $N_1 \setminus S$ and of $N_2 \setminus S$. No field equation is used.
3. (Zeroth law.) Let $n = 4$ and suppose $g$ satisfies Einstein's equation $G_{ab} = 8\pi T_{ab}$ (units $G = c = 1$) with a stress–energy tensor obeying the dominant energy condition: $-T^a{}_b u^b$ is future-directed causal or zero for every future-directed causal $u$. Then $\kappa$ is constant on every connected Killing horizon of $\chi$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)

## Remarks

In the proof of part 3 the generators of a Killing horizon have vanishing expansion and shear, so the null Raychaudhuri equation gives $R_{ab}\chi^a\chi^b = 0$ on $N$; the dominant energy condition then forces $T^a{}_b\chi^b$ to be proportional to $\chi^a$, and a Killing identity expressing $\chi_{[d}\nabla_{e]}\kappa$ through $\chi_{[d}R_{e]f}\chi^f$ makes $\nabla_a\kappa$ proportional to $\chi_a$. For the Schwarzschild horizon with $\chi = \partial_t$, $\kappa = 1/(4M)$, the value used on [the Bekenstein–Hawking entropy page](../../physical-cosmology/black-holes/bekenstein-hawking-entropy-and-the-first-law.md). For the Kerr horizon with $\chi = \partial_t + \Omega_H\partial_\phi$, $\kappa = (r_+ - r_-)/(2(r_+^2 + a^2))$, which vanishes exactly in the extremal case ([frame dragging around a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md)). Rácz and Wald showed conversely that, under suitable global conditions, a Killing horizon with constant nonzero $\kappa$ is part of a bifurcate Killing horizon of an extended spacetime.

## Sources

- J. M. Bardeen, B. Carter and S. W. Hawking, "The four laws of black hole mechanics", *Communications in Mathematical Physics* 31 (1973), 161–170. https://doi.org/10.1007/BF01645742
- B. S. Kay and R. M. Wald, "Theorems on the uniqueness and thermal properties of stationary, nonsingular, quasifree states on spacetimes with a bifurcate Killing horizon", *Physics Reports* 207 (1991), 49–136. https://doi.org/10.1016/0370-1573(91)90015-E
- I. Rácz and R. M. Wald, "Extensions of spacetimes with Killing horizons", *Classical and Quantum Gravity* 9 (1992), 2643–2656. https://doi.org/10.1088/0264-9381/9/12/008
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, §12.5 (surface gravity of a Killing horizon and the zeroth law).
- R. M. Wald, "The thermodynamics of black holes", *Living Reviews in Relativity* 4 (2001), 6. https://doi.org/10.12942/lrr-2001-6, §2 (Killing horizons, surface gravity and the zeroth law).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §27.10 (black-hole entropy).
