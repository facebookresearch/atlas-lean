# 1:2:3 scaling invariance of the KPZ fixed point

The KPZ fixed point is invariant in law under the 1:2:3 rescaling of height, space and time.

Let $\mathfrak h(t,x;\mathfrak h_0)$ be the KPZ fixed point at time $t\ge0$ and place $x\in\mathbb R$, with deterministic initial profile $\mathfrak h_0\in\mathrm{UC}$ and $\mathfrak h(0,x;\mathfrak h_0)=\mathfrak h_0(x)$. Here $\mathrm{UC}$ consists of the upper semicontinuous functions $\mathbb R\to[-\infty,\infty)$ that are bounded above by $a+b|x|$ for some real constants and are not identically $-\infty$, with the local hypograph topology of Matetski–Quastel–Remenik §3.1.

Fix $\alpha>0$ and use the convention $c(-\infty)=-\infty$ for any $c>0$. The rescaled initial profile $g(x)=\alpha^{-1}\mathfrak h_0(\alpha^2x)$ belongs to $\mathrm{UC}$. For every finite list $(t_i,x_i)_{i=1}^m$ with $m\ge1$, $t_i\ge0$ and $x_i\in\mathbb R$, the vectors

$$
\bigl(\alpha\,\mathfrak h(\alpha^{-3}t_i,\alpha^{-2}x_i;g)\bigr)_{i=1}^m
\qquad\text{and}\qquad
\bigl(\mathfrak h(t_i,x_i;\mathfrak h_0)\bigr)_{i=1}^m
$$

have the same probability law on $[-\infty,\infty)^m$ with its Borel $\sigma$-algebra. The times need not be distinct.

## Depends on

- [KPZ fixed point](../kpz-fixed-point.md)
- [UC](../uc.md)
- [Local hypograph](../local-hypograph.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Convergence of TASEP to the KPZ fixed point](../tasep-converges-to-the-kpz-fixed-point.md): convergence jointly at finitely many positive times.
- [Locally UCConverges](../locally-ucconverges.md): the local convergence criterion with fixed spatial cutoffs that must be compared with the topology used in the scaling limit.
- [Height cylinder](../height-cylinder.md): finite-coordinate lower cylinders in the state space.

## Expansion

- State an initial-data approximation for arbitrary profiles in $\mathrm{UC}$ with an explicit microscopic height-offset convention compatible with Theorem 3.13. Account for the two approximation steps in §3.2: profiles that are finite at finitely many points and $-\infty$ elsewhere, and their approximation by densely packed particle blocks.
- State the rescaling identity for the same microscopic height evolution at the two mesh sizes, including its spatial interpolation convention. Identify a dilation-compatible hypograph convergence criterion and justify its use with Theorem 3.13, or give compatible approximations at both scales. Keep track of the boundaries of any fixed spatial cutoffs.
- State the passage from the profile-law limit under this rescaling to the joint law at a finite list of space-time points, including measurability of the finite-coordinate evaluations from the lower cylinders of §3.1.

## Sources

- K. Matetski, J. Quastel, and D. Remenik, [*The KPZ fixed point*](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), *Acta Math.* 227 (2021), 115–203: Theorem 4.5(i), p. 154, for the scaling identity, and the first paragraph of p. 155 for its deduction from Theorem 3.13. Section 3.1, pp. 136–137, gives $\mathrm{UC}$, local hypograph convergence, and its measurable lower cylinders; Definition 3.12 and Theorem 3.13, p. 149, give the fixed point and the joint profile convergence with the prescribed time-zero initial condition. The microscopic rescaling is (3.1), p. 135, with the height convention (2.1), p. 120, and the approximation and interpolation discussion in §3.2, pp. 139–140.
