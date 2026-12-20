# Four-length continuation for mixed string end conditions

Consider a string of length $L>0$ with homogeneous endpoint conditions $u(0,t)=0$ and $u_x(L,t)=0$. For a continuous real profile $h$ on $[0,L]$ with $h(0)=0$, its continuation $H$ by the wave reflection rule has period $4L$. It equals $h$ on $[0,L]$, is reflected **oddly** across $0$, and **evenly** across $L$:

$$H(-x)=-H(x),\qquad H(2L-x)=H(x),\qquad H(x+4L)=H(x).$$

The period here is a period of the continued spatial data. This does not assert that $4L$ is their smallest positive period, or that arbitrary continuous data produce a classical wave at the boundary.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the Neumann condition prescribes the spatial derivative at the right end, not the displacement there.

## Proof depends on

- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md): first reflect $h$ evenly across $L$ onto $[0,2L]$. This doubled profile has value $h(0)=0$ at both $0$ and $2L$, so its odd periodic extension has period $4L$ and retains the required even reflection across $L$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=92), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.5, “Finite interval: method of continuation,” cases (a)–(b) and diagram (c), printed p. 82. The single-end continuation rule is Corollary 2.6.4, p. 80. Ivrii states the spatial period and depicts the two reflection signs; the PR description verifies the period by composing the reflections.
- Pinned Mathlib’s [antiperiodicity implies periodicity at twice the shift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L254-L257) applies once $H(x+2L)=-H(x)$ is known; it does not establish the endpoint reflection rules.
