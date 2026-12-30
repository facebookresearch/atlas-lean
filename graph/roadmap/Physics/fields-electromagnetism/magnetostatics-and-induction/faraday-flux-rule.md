# The flux rule for a fixed circuit

For a circuit fixed in space, Faraday's law $\nabla\times E = -\partial_t B$ and Stokes' theorem give the flux rule: the electromotive force around the circuit is minus the rate of change of the magnetic flux through any surface bounded by it.

Let $S \subset \mathbb R^3$ be a compact oriented $C^2$ surface with boundary curve $\Gamma = \partial S$, a closed $C^1$ curve oriented compatibly with $S$ (right-hand rule), both independent of time. Let $J$ be an open interval and $E, B$ continuously differentiable on a neighbourhood of $S \times J$, with

$$\nabla\times E = -\frac{\partial B}{\partial t}.$$

Then for every $t \in J$, with $n$ the unit normal of $S$,

$$\mathcal E(t) := \oint_\Gamma E(\cdot, t)\cdot ds = -\frac{d}{dt}\int_S B(\cdot, t)\cdot n\, dA .$$

For moving circuits the electromotive force also contains $\oint (v\times B)\cdot ds$; the source discusses circuits where the naive flux rule then fails.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof is Stokes' theorem $\oint_\Gamma E\cdot ds = \int_S (\nabla\times E)\cdot n\, dA$ followed by differentiation under the integral sign in $t$ (continuous $\partial_t B$ on a compact set). A good expansion adds a page for the Kelvin–Stokes theorem for an oriented $C^2$ surface in $\mathbb R^3$, first for a parametrized patch $\Phi : [0,1]^2 \to \mathbb R^3$ by pulling back to Green's theorem in the plane, and a page for the moving-circuit form with the $v\times B$ term.

- Prove that for every $t\in J$, $\oint_\Gamma E(\cdot,t)\cdot ds=\int_S(\nabla\times E)(\cdot,t)\cdot n\,dA$ (used without proof in Feynman et al., 2010, §17-1, Eq. (17.2)).
- Prove that for every $t\in J$, $\frac{d}{dt}\int_S B(\cdot,t)\cdot n\,dA=\int_S\frac{\partial B}{\partial t}(\cdot,t)\cdot n\,dA$ (stated without proof in Feynman et al., 2010, §17-1, Eq. (17.3)).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 17-1, Eqs. (17.1)–(17.3), and Section 17-2; free online edition, California Institute of Technology, [Chapter 17](https://www.feynmanlectures.caltech.edu/II_17.html).
