# Beffara's uniqueness lemma

Let $D$ be a bounded Jordan domain in the complex plane, with distinct boundary marks $a_1,a_\tau,a_{\tau^2}$ in counterclockwise order, where $\tau=e^{2\pi i/3}$. There is exactly one triple of continuous real-valued functions on $\overline D$ satisfying the [contour and boundary conditions](beffara-conditions.md). Its components are harmonic in $D$ and conformally invariant: if $\psi$ is a conformal equivalence to another such domain carrying each mark to its counterpart, the triple there pulls back by $\psi$ to the triple here.

## Depends on

- [Contour and boundary conditions for Beffara's triple](beffara-conditions.md)
- [Harmonic functions](../../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Conformal homeomorphism of closures](../is-conformal-homeomorph.md)

## Proof depends on

- [The two holomorphic combinations of the triple](holomorphic-combinations.md)
- [The argument principle with continuous boundary values](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/jordan-argument-principle.md)
- [Riemann mapping theorem](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Homeomorphic extension of a Riemann map on a Jordan domain](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/caratheodory-extension-for-jordan-domains.md)

## Remarks

The source's claims beyond the statement above.

In the proof of Lemma 3.11 (p. 178), Sun uses the winding of the boundary trace and the argument principle to identify $F=f_1+\tau f_\tau+\tau^2 f_{\tau^2}$ as the unique conformal equivalence with the marked equilateral triangle of vertices $1,\tau,\tau^2$. The three components are determined by $F$ and their sum.

## Expansion

Sun states the lemma for real-valued triples but uses convex combinations on the boundary in the winding argument. Separate the justification of the side constraint for that class from the zero count for $F-w$ at points $w$ off the triangle boundary. Do not assume injectivity of the boundary trace. Also isolate the existence and uniqueness of the three-point normalization and the recovery of the three real coordinates from $F$ and their sum.

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://arxiv.org/pdf/0911.0063v2#page=24), *Probability Surveys* 8 (2011), Definition 3.1 and the definition of conformal equivalence, pp. 170–171; §3.4, Lemma 3.11 (attributed there to Beffara) and its proof, p. 178, for the uniqueness, harmonicity, invariance and map identification. The indices here label the marks opposite Sun's arcs.
- W. Werner, [*Lectures on two-dimensional critical percolation*](https://arxiv.org/pdf/0710.0856v3#page=28), lecture notes, arXiv:0710.0856v3 (2008), §2.1, p. 19, and §2.2, pp. 23–24, for the three-point normalization, real-coordinate identities and reduction to the equilateral triangle.
