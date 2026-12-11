# Stability of the local paracontrolled flow

Let $z\in(1/2,2/3)$ and consider the local controlled solutions associated with two rough data $\mathbf X,\mathbf Y$ and initial data $u_0,v_0\in\mathcal C^{-z}(\mathbb T^3)$. Use the common controlled parameters of the construction. On a common interval $[0,T]$ up to the two local lifetimes, suppose the rough data are bounded by $R$ in the product norm. Write $\Phi_{\mathbf X},\Phi_{\mathbf Y}$ for the controlled remainders, $d_L$ for the controlled distance on this interval, and $d_{\mathcal X}$ for the rough-data distance on the same interval. The stability estimate is

$$
\|\Phi_{\mathbf X}-\Phi_{\mathbf Y}\|_{C([0,T];\mathcal C^{-z})}
\ \lesssim\ d_L(\Phi_{\mathbf X},\Phi_{\mathbf Y})
\ \lesssim_R\ d_{\mathcal X}(\mathbf X,\mathbf Y)+\|u_0-v_0\|_{\mathcal C^{-z}}.
$$

The local flow extends continuously in its initial condition and enhanced datum, with a lower semicontinuous choice of positive local time on which it agrees with the smooth flow. This is a lower bound on an interval of agreement, not a claim about continuity of a maximal blow-up time.

## Depends on

- [Local paracontrolled fixed point for the 3D cubic equation](local-fixed-point.md)
- [The time-weighted controlled remainder for the 3D cubic equation](controlled-remainder.md)
- [The six-component enhanced data for the 3D cubic equation](enhanced-data.md)
- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Contraction on a complete invariant set](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Expansion

Link the two-data contraction estimate in the common controlled metric, and the positive lower semicontinuous local-time choice for the stopped smooth flows in Theorem 1.1.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): Theorem 1.1, p. 3, together with the common-lifetime estimate in Proposition 3.12, p. 24, and the range $1/2<z<2/3$ defining the controlled class in Definition 3.3 and used in Theorem 3.11.
