# Hilbert's twenty-second problem: uniformization by automorphic functions

Every simply connected Riemann surface is conformally isomorphic to the Riemann sphere, to the complex plane or to the open unit disc. This is the uniformization theorem of Koebe and Poincaré (1907). Since every Riemann surface is covered by a simply connected one, every Riemann surface is a quotient of the sphere, the plane or the disc by a group of conformal automorphisms.

Hilbert recalls that an algebraic relation between two variables can be uniformized by automorphic functions of one variable, and that Poincaré had extended this to arbitrary analytic relations between two variables. He asks for "an elucidation and resolution" of a difficulty in the second result: whether the two uniformizing functions can be chosen so that all regular points of the analytic relation are reached, without exceptional points (Problem 22, pp. 471–472). The standard modern reading is the uniformization theorem for Riemann surfaces: the Riemann surface of the relation is the image of its universal covering, which is the sphere, the plane or the disc, and the covering map reaches every point. In this reading the answer is yes. Hilbert also names the uniformization of relations among three or more variables; the statements of this card are about one complex dimension only.

## Idea

The equation $x^2 + y^2 = 1$ is solved identically by $x = \cos t$, $y = \sin t$, and every solution, real or complex, is obtained from some complex $t$. The functions $\cos$ and $\sin$ are single-valued, while $y = \sqrt{1 - x^2}$ is not. To uniformize a relation between $x$ and $y$ is to find such a parameter $t$. For a cubic equation $y^2 = 4x^3 - ax - b$ with $a^3 \ne 27 b^2$, so that the cubic polynomial has no repeated root, the elliptic functions of Weierstrass do it, with $t$ in the plane: $x = \wp(t)$ and $y = \wp'(t)$ for a lattice with invariants $a$ and $b$, and [this parametrization is a bijection](../../../../../../Analysis/special-functions/elliptic-functions/the-weierstrass-parametrization-is-a-bijection/bijective-weierstrass-param-quot.md) from the torus of the lattice onto the curve with its point at infinity. For curves of higher genus there is no parameter in the plane. Klein and Poincaré discovered that the parameter then lives in the unit disc, and that the uniformizing functions are invariant under a discrete group of motions of the hyperbolic plane, as $\cos$ and $\sin$ are invariant under $t \mapsto t + 2\pi$.

The modern statement has two steps. Unwind the surface $S$ of the relation to its universal covering $\widetilde{S}$, a simply connected surface that maps onto $S$. Then identify $\widetilde{S}$. That there are only three simply connected Riemann surfaces is the hard step. It is a far-reaching extension of the [Riemann mapping theorem](../../../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md), in which the surface is a subset of the plane. Which of the three occurs is decided by the topology of $S$ in all but a few cases: the sphere covers only itself, the plane covers only itself, the punctured plane and the tori, and everything else is covered by the disc.

## Statements

- [Uniformization theorem](uniformization-theorem.md)
- [Riemann surfaces as quotients of the sphere, the plane and the disc](riemann-surfaces-as-quotients.md): the form of the theorem for surfaces that are not simply connected, which gives the automorphic functions of the problem

## In Mathlib

- [Simply connected spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean#L41 "SimplyConnectedSpace")
- [Covering maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L287 "IsCoveringMap")
- [The open unit disc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UnitDisc/Basic.lean#L30 "Complex.UnitDisc")
- [The upper half-plane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Basic.lean#L28 "UpperHalfPlane")
- [Liouville's theorem: a bounded entire function is constant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Liouville.lean#L117 "Differentiable.apply_eq_apply_of_bounded")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 22, pp. 471–472. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- P. Koebe, *Über die Uniformisierung beliebiger analytischer Kurven*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1907), 191–210.
- H. Poincaré, *Sur l'uniformisation des fonctions analytiques*, Acta Math. 31 (1908), 1–63.
- L. Bers, *On Hilbert's 22nd problem*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 559–609.
- W. Abikoff, *The uniformization theorem*, Amer. Math. Monthly 88 (1981), 574–592.
- H. P. de Saint-Gervais, *Uniformization of Riemann Surfaces: Revisiting a Hundred-Year-Old Theorem*, Heritage of European Mathematics, European Mathematical Society, 2016.
- J. Milnor, *Dynamics in One Complex Variable*, Vieweg, 2000, Sections 1 and 2 (read in arXiv:math/9201272v1).
