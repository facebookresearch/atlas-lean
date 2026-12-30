# Contact threshold and forces in a preloaded bolted joint

Model the bolt and the clamped members as parallel linear springs of axial stiffness $k_b>0$ and $k_m>0$, with preload $F_i>0$. Apply an axial tensile load $P\ge 0$ at the outer faces, with no thermal load. All parameters are real. Write

$$
C=\frac{k_b}{k_b+k_m},\qquad P_0=\frac{F_i}{1-C}.
$$

Let $x$ satisfy the closed-joint trial balance $k_b x+k_m x=P$ and let $Q=F_i-k_m x$ be the trial clamping force. Denote the actual bolt tension and clamping force under the unilateral contact rule by $F_b$ and $F_m$.

The separation threshold $P_0$ is positive. Contact, including the limiting state, is admissible exactly when $Q\ge 0$, equivalently $P\le P_0$. In this range the forces are

$$
F_b=F_i+CP,\qquad F_m=F_i-(1-C)P.
$$

At $P=P_0$ the clamping force is zero and $F_b=P_0$. For $P>P_0$ the joint is open, $F_m=0$ and $F_b=P$. The sign test applies to $Q$, not to $F_m$, which is also zero throughout the open range.

## Expansion

Remaining results: the contact criterion, the forces at the separation threshold and the forces after separation.

## Depends on

- [Compatible deformation of a preloaded bolted joint](compatible-deformation-of-a-preloaded-joint.md)
- [Bolt stiffness fraction](bolt-stiffness-fraction.md)

## Proof depends on

- [The bolt stiffness fraction lies strictly between zero and one](bolt-stiffness-fraction-bounds.md),
  for positivity of $1-C$
- [Bolt tension increase and clamping force loss in the closed-joint trial](closed-joint-load-sharing.md),
  for the trial changes in bolt tension and member compression
- The contact inequality: `le_div_iff₀'` (Mathlib, `Algebra/Order/GroupWithZero/Basic.lean`, line 1444).

## Sources

The positive threshold, the two-way contact test and the force formulas in all cases, including equality, are derived here from the model and the stated convention at zero trial compression.

- Jeffrey A. Chambers, [*Preloaded Joint Analysis Methodology for Space Flight Systems*](https://ntrs.nasa.gov/api/citations/19960012183/downloads/19960012183.pdf), NASA TM 106943 (1995), p. 9, Fig. 5(b), and pp. 10–11, (19), (29)–(30), for the free-face load model; pp. 18–19, Fig. 12 and the paragraph preceding (66), for exhaustion of preload and the bolt-only regime. In (67) the separation load denotes the unloading share, not the external load.
- John K. Ramsey, [*Mechanics of Preloaded Bolt Tensile Loading With Focus on Load Introduction Factor*](https://ntrs.nasa.gov/api/citations/20250005284/downloads/TM-20250005284_Corrected%20Copy_073026.pdf), NASA/TM-20250005284 (2025, corrected copy issued August 2026), p. 13, (23)–(25), for the bolt force convention; §4, p. 16, the paragraph before (41), for complete separation and the bolt carrying the external force; pp. 16–17, (41)–(42), for the external separation load with load introduction factor one and zero thermal load.
- J. E. Shigley and C. R. Mischke, [*Mechanical Engineering Design*](https://books.google.com/books?id=hlaLMgEACAAJ), 6th edition, McGraw-Hill, 2001, for bolted joints in tension (not read; unverified).
