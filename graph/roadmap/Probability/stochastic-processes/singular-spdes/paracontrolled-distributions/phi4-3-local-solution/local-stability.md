# Stability of the local paracontrolled flow

Let $z\in(1/2,2/3)$, let $v_0,w_0\in c^{-z}(\mathbb T^3)$ be remainder initial data in the smooth-completion trace convention, and let $\mathbf X,\mathbf Y$ be two enhanced data. Use common controlled parameters $L$ and write $(\Phi_{\mathbf X},\Phi_{\mathbf X}')$, $(\Phi_{\mathbf Y},\Phi_{\mathbf Y}')$ for the two local fixed points. Write $d_{L,S}$ for the distance between controlled pairs on $[0,S]$, using each pair's own enhancement to form its remainder, and $d_{\mathcal X,S}$ for the rough-data distance on that interval.

On a common short-time interval $[0,S]$ of the construction, with bounded enhanced data and the fixed points in their controlled balls, the two-data estimate is

$$
d_{L,S}\bigl((\Phi_{\mathbf X},\Phi_{\mathbf X}'),(\Phi_{\mathbf Y},\Phi_{\mathbf Y}')\bigr)
\le C\bigl(d_{\mathcal X,S}(\mathbf X,\mathbf Y)+\|v_0-w_0\|_{\mathcal C^{-z}}\bigr).
$$

This is the controlled-distance estimate, with a constant for the local interval and bounds of the construction; it is not an estimate of the unweighted path sup norm by the weighted distance alone. The local flow has continuous dependence on its data and a positive lower semicontinuous choice of local time as in Theorem 1.1. The comparison with regular inputs is in the signed mixed-product convention of the fixed-point page. The chosen time is not asserted to be a maximal blow-up time.

## Depends on

- [Local paracontrolled fixed point for the 3D cubic equation](local-fixed-point.md)
- [The time-weighted controlled remainder for the 3D cubic equation](controlled-remainder.md)
- [The six-component enhanced data for the 3D cubic equation](enhanced-data.md)
- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Local paracontrolled fixed point for the 3D cubic equation](local-fixed-point.md) (the controlled invariant ball and short-time estimates)
- [Contraction on a complete invariant set](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Expansion

Record the invariant-ball bound (16), the contraction bound (17), and the extra mixed-product differences when the enhancement changes. Track the heat term from the difference of the remainder initial data. Separate continuity of the stopped flow and the lower semicontinuous choice of local time from any quantitative bound for an unweighted path norm.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): Theorem 1.1, p. 3, for continuity and the time choice; Definition 3.3, p. 13, and Theorem 3.11, pp. 21–23, for the controlled class, positive range of $z$ and local estimates; Proposition 3.12, p. 24, for the bound on the controlled distance (the second inequality in its display).
