# Spatial Hölder bound and tightness of rescaled TASEP

Fix $t>0$ and $h_0\in\mathrm{UC}$. Let $h^\varepsilon$ be the linearly interpolated, 1:2:3 rescaled TASEP height with initial data depending on $\varepsilon>0$, with $h^\varepsilon(0,\cdot)$ converging in distribution to $h_0$ in the local hypograph topology on $\mathrm{UC}$. For real $M>0$ and $0\le\beta<1/2$ define

$$
[f]_{\beta,[-M,M]}=\sup_{x,y\in[-M,M],\ x\ne y}\frac{|f(x)-f(y)|}{|x-y|^\beta}.
$$

Then

$$
\lim_{A\to\infty}\limsup_{\varepsilon\downarrow0}\mathbb P\bigl([h^\varepsilon(t,\cdot)]_{\beta,[-M,M]}>A\bigr)=0.
$$

The positive-time laws are asymptotically tight on $\mathrm{UC}$ as $\varepsilon\downarrow0$: the infimum over compact $K\subset\mathrm{UC}$ of $\limsup_{\varepsilon\downarrow0}\mathbb P(h^\varepsilon(t,\cdot)\notin K)$ is zero.

## Depends on

- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Upper semicontinuous profiles, UC](../uc.md)
- [Local hypograph convergence on UC](../locally-ucconverges.md)
- [Weak convergence of probability laws via bounded continuous tests](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Tight family of probability measures](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Right-finite TASEP Fredholm formula](right-finite-fredholm-formula.md)
- [Trace-class operators](../../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Expansion

Link the two-point tail-to-increment moment identity (Lemma C.3), the trace-norm two-point bounds and Kolmogorov estimate (Lemma C.2), and the uniform linear upper envelope from stationary comparison paths and order preservation in the tightness argument of §3.5.

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); (3.6), p. 138; Theorem 3.9, (3.28), pp. 147–148, including the compact-set criterion and upper-envelope argument on p. 148; Appendix C.2, pp. 189–191 and following.
