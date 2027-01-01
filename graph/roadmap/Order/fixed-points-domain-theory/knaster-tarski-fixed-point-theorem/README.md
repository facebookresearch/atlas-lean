# Knaster–Tarski fixed-point theorem

Every monotone map $f$ on a complete lattice $\alpha$ has a least fixed point, $\inf\{a : f(a) \le a\}$, and a greatest fixed point, $\sup\{a : a \le f(a)\}$; more generally, the fixed points of $f$, with the order of $\alpha$, form a complete lattice.

## Idea

The infimum $m$ of all pre-fixed points $\{a : f(a) \le a\}$ is below each of them, so by monotonicity $f(m)$ is below each of their images and hence below each of them, giving $f(m) \le m$; then $f(f(m)) \le f(m)$ makes $f(m)$ a pre-fixed point, so $m \le f(m)$ and $m$ is fixed. Applied to the dual order this gives the greatest fixed point, and applied to the restriction of $f$ to an interval above a set of fixed points it gives their least upper bound among fixed points. No continuity is needed, only monotonicity and completeness.

## Statements

- [The least fixed point of a monotone map on a complete lattice](is-least-lfp.md)
- [Least fixed point of a monotone map](lfp.md): the definition as an infimum of pre-fixed points.
- [The least fixed point is the least pre-fixed point](is-least-lfp-le.md)
- [Simultaneous least fixed points as nested least fixed points](simultaneous-least-fixed-points-as-nested-least-fixed-points.md)
- [Greatest fixed point of a monotone map](gfp.md): the dual definition.
- [The greatest fixed point of a monotone map on a complete lattice](is-greatest-gfp.md): the dual statement.
- [The fixed points of a monotone map form a complete lattice](fixed-points-complete-lattice.md): the full theorem.
- [Davis's characterization of complete lattices](fixed-point-property-implies-complete.md): the converse needs only the existence of a fixed point for each monotone self-map.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Order/FixedPoints.lean`.
