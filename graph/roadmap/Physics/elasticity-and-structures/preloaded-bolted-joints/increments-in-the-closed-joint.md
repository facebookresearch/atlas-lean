# Force increments in the closed-joint trial

For a preloaded joint under axial tension applied at the outer faces, take real bolt and member stiffnesses $k_b,k_m>0$, preload $F_i>0$ and tensile load $P\ge 0$. Put $C=k_b/(k_b+k_m)$.

The closed-joint trial balance $k_b x+k_m x=P$ holds for a real displacement $x$ exactly when $x$ is the spring displacement for load $P$ and stiffness $k_b+k_m$:

$$
x=\frac{P}{k_b+k_m}.
$$

For this trial, $x\ge 0$, $0<C<1$, and the increase in bolt tension and the reduction in clamping force are respectively

$$
k_b x=CP,\qquad k_m x=(1-C)P.
$$

These are trial increments even if the reduction exceeds $F_i$.

## Expansion

Remaining results: the trial displacement, its nonnegativity, the bounds on $C$ and the two force increments.

## Depends on

- [Compatible deformation of a preloaded bolted joint](compatible-deformation-of-a-preloaded-joint.md)
- [Tip displacement F / k of a spring under an end force](../elasticity-boundary-value-problems/compliance-sensitivity-of-an-end-loaded-bar/tip-displacement.md)

## Proof depends on

- The trial displacement: `eq_div_iff` (Mathlib, `Algebra/GroupWithZero/Units/Basic.lean`, line 352). The upper bound on $C$: `div_lt_one` (Mathlib, `Algebra/Order/Field/Basic.lean`, line 47).

## Sources

The equivalence, sign bounds and both trial increments for arbitrary $P\ge 0$ are derived here from the closed-joint equations. Extending the trial past contact loss is an algebraic calculation only; neither report is cited for a physical continuation of those equations.

- Jeffrey A. Chambers, [*Preloaded Joint Analysis Methodology for Space Flight Systems*](https://ntrs.nasa.gov/api/citations/19960012183/downloads/19960012183.pdf), NASA TM 106943 (1995), p. 9, Fig. 5(b), for the equal displacement changes at free-face loading ($n=1$); p. 10, (19), for force balance; p. 11, (29)–(30), for the stiffness fraction and the bolt increment while closed.
- John K. Ramsey, [*Mechanics of Preloaded Bolt Tensile Loading With Focus on Load Introduction Factor*](https://ntrs.nasa.gov/api/citations/20250005284/downloads/TM-20250005284_Corrected%20Copy_073026.pdf), NASA/TM-20250005284 (2025, corrected copy issued August 2026), p. 10, (14)–(15), for the effective stiffness and relative displacement under mechanical loading, and p. 13, (23)–(25), for the bolt load convention with load introduction factor one.
