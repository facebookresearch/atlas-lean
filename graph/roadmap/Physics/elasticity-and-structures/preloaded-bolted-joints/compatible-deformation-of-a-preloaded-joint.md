# Compatible deformation of a preloaded bolted joint

Consider two parallel linear springs along the bolt axis, with bolt stiffness $k_b>0$, member stiffness $k_m>0$ and preload $F_i>0$. Initially the bolt tension and the magnitude of the compression in the clamped members both equal $F_i$. Apply a tensile load $P\ge 0$ at the outer faces of the members, with no change in temperature. All quantities are real.

In the **closed-joint trial**, the increase in bolt length and the reduction in member compression have the same displacement $x$. The increase in bolt tension is $k_b x$ and the loss of clamping force is $k_m x$. The balance equation and the trial clamping force $Q$ are

$$
k_b x+k_m x=P,\qquad Q=F_i-k_m x.
$$

The **unilateral contact rule** admits this trial if $Q\ge 0$, counting zero as the onset of separation. If $Q<0$, the joint is open. The actual clamping force $F_m$ and bolt tension $F_b$ are defined by

$$
F_m=\begin{cases}Q& Q\ge 0,\\0& Q<0,\end{cases}
\qquad F_b=P+F_m.
$$

The trial displacement is not a prescription for the bolt extension after separation.

## Depends on

- [Contact Force](../contact-and-tribology/contact-and-lubrication/contact-force.md) for the signed residual $Q$, with stiffness $k_m$, load $F_i$ and displacement $x$.

## Sources

Writing the remaining compression as a signed trial quantity $Q$ for any load is a modelling convention here. The case $Q=0$ denotes the limiting closed state. Negative $Q$ is not a physical force.

- Jeffrey A. Chambers, [*Preloaded Joint Analysis Methodology for Space Flight Systems*](https://ntrs.nasa.gov/api/citations/19960012183/downloads/19960012183.pdf), NASA TM 106943 (1995), p. 9 (PDF p. 11), the preload paragraph and the free-face case $n=1$ beside Fig. 5(b), for equal initial forces in opposite senses and equal displacement changes; p. 10, Fig. 6 and (19), for the balance of the two force increments. See p. 18, Fig. 12, and p. 19, the paragraph before (66), for exhaustion of compression and subsequent loading of the bolt alone.
- John K. Ramsey, [*Mechanics of Preloaded Bolt Tensile Loading With Focus on Load Introduction Factor*](https://ntrs.nasa.gov/api/citations/20250005284/downloads/TM-20250005284_Corrected%20Copy_073026.pdf), NASA/TM-20250005284 (2025, corrected copy issued August 2026), §4, p. 16, the paragraph leading to (41), for the binary contact assumption and the absence of load transfer between fully separated members.
