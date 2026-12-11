# Four-length continuation for mixed string end conditions

Consider a string of length $L>0$ with homogeneous endpoint conditions $u(0,t)=0$ and $u_x(L,t)=0$. For a continuous real profile $h$ on $[0,L]$ with $h(0)=0$, its continuation $H$ by the wave reflection rule has period $4L$. It equals $h$ on $[0,L]$, is reflected **oddly** across $0$, and **evenly** across $L$:

$$H(-x)=-H(x),\qquad H(2L-x)=H(x),\qquad H(x+4L)=H(x).$$

The period here is a period of the continued spatial data. This does not assert that $4L$ is their smallest positive period, or that arbitrary continuous data produce a classical wave at the boundary.

## Depends on

- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md): the odd continuation through a Dirichlet endpoint uses the same local reflection as in the fixed-end problem. At the other endpoint here the sign is different.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the Neumann condition prescribes the spatial derivative at the right end, not the displacement there.

## Proof depends on

- [Periodicity](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/periodic-solution-add-period.md): periodicity means equality after translation. Composing the two endpoint reflections translates by $2L$ and changes sign once; the next pair of reflections restores the original sign.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=92), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.5, “Finite interval: method of continuation,” cases (a)–(b) and diagram (c), printed p. 82. The single-end continuation rule is Corollary 2.6.4, p. 80. Ivrii states the period and illustrates the successive reflections; the composition calculation verifies that period.
