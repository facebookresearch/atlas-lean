# Local paracontrolled fixed point for the 3D cubic equation

Let $z\in(1/2,2/3)$, $u_0\in\mathcal C^{-z}(\mathbb T^3)$ and $\mathbf X$ be a rough datum. Use the signed integral $I=-H$ and the controlled pair class $\mathcal D_{T,\mathbf X}^L$. Take the enhanced coordinates in the signed convention: for the positive-integral coordinates $(X,Y,V,D,A,B)$ of the enhanced datum, use $(X,Y,-V,-D,-A,-B)$ in the signed products. Thus the first, second and signed integrated-cubic coordinates are $X$, $X^{\diamond 2}=Y$ and $I(X^{\diamond 3})=-V$. Take the parameters $L$ for which the estimates of Propositions 3.6 and 3.8 hold. For a pair $(\Phi,\Phi')$ define

$$
\Gamma(\Phi,\Phi')=P_{\cdot}u_0+I(X^{\diamond 3})+3I(\Phi\diamond X^{\diamond 2})+3I(\Phi^2\diamond X)+I(\Phi^3).
$$

Here $I(\Phi^2\diamond X)$ and $I(\Phi\diamond X^{\diamond 2})$ are the integrated products defined by Proposition 3.6 and Corollary 3.9, not pointwise products. In the product involving the Wick square the additional term $J(\Phi',\mathbf X)$ is the extension of Proposition 3.8. The map used on pairs is $(\Phi,\Phi')\mapsto(\Gamma(\Phi,\Phi'),\Phi)$. For a suitable choice of parameters and a sufficiently short interval $[0,T]$ with $T>0$, this map has a unique fixed point in the controlled class.

## Depends on

- [The time-weighted controlled remainder for the 3D cubic equation](controlled-remainder.md)
- [The six-component enhanced data for the 3D cubic equation](enhanced-data.md)
- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)
- [Heat semigroup and parabolic Schauder estimates](../parabolic-schauder-estimates-in-besov-spaces.md)

## Proof depends on

- [Bony paraproduct and resonant product](../bony-paraproduct-and-resonant-product-estimates.md)
- [Gubinelli–Imkeller–Perkowski resonant commutator](../gip-commutator-lemma-for-resonant-products.md)
- [Contraction on a complete invariant set](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Uniqueness of a contraction fixed point](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Expansion

Link the integrated product extensions (Proposition 3.6 and Corollary 3.9), including the mixed-regularity term in Proposition 3.8; the semigroup–paraproduct commutation in Lemma 2.5 and Proposition 2.7; and the invariant-ball and short-time contraction estimates (16)–(17) in the controlled metric.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): §3.1, Proposition 3.6, p. 14; §3.2, Proposition 3.8, p. 17, and Corollary 3.9, pp. 19–20; §3.3, the map preceding (16) and the fixed-point conclusion of Theorem 3.11, pp. 21–23.
- M. Gubinelli, P. Imkeller and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, [published edition](https://doi.org/10.1017/fmp.2015.2); §2, Lemmas 2.1 and 2.4 for the Bony and spatial commutator estimates.
