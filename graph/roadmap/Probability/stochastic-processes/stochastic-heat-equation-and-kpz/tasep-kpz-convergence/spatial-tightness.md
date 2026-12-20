# Spatial Hölder bound and tightness of rescaled TASEP

Fix $t>0$ and $h_0\in\mathrm{UC}$. Let $h^\varepsilon$ be the linearly interpolated, 1:2:3 rescaled TASEP height with initial data and height offset depending on $\varepsilon>0$, with $h^\varepsilon(0,\cdot)$ converging in distribution to $h_0$ in the local hypograph topology on $\mathrm{UC}$. At this scale the interpolated spatial profiles are real and continuous. For a real continuous profile $f$, real $M>0$ and $0<\beta<1/2$, define

$$
[f]_{\beta,[-M,M]}=\sup_{x,y\in[-M,M],\ x\ne y}\frac{|f(x)-f(y)|}{|x-y|^\beta}.
$$

Then

$$
\lim_{A\to\infty}\limsup_{\varepsilon\downarrow0}\mathbb P\bigl([h^\varepsilon(t,\cdot)]_{\beta,[-M,M]}\ge A\bigr)=0.
$$

For this fixed $t$, the family of laws of $h^\varepsilon(t,\cdot)$ for $0<\varepsilon<1$ is tight in $\mathrm{UC}$, hence precompact in the topology of weak convergence of probability measures.

## Depends on

- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Upper semicontinuous profiles, UC](../uc.md)
- [Local hypograph convergence on UC](../locally-ucconverges.md)
- [Weak convergence of probability laws via bounded continuous tests](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Hölder continuity on a set](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)
- [Real continuous profile](../is-continuous-profile.md)
- [Tight family of probability measures](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Right-finite TASEP Fredholm formula](right-finite-fredholm-formula.md)
- [Trace-class operators](../../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)
- [Kolmogorov continuous-modification theorem](../../../stochastic-calculus/kolmogorov-continuity-theorem/exists-continuous-modification.md)

## Expansion

Link the two-point tail-to-increment moment identity (Lemma C.3), the trace-norm estimates of the two-point determinants beginning with (C.5), and the moment-to-Hölder probability estimate (Lemma C.2). For (C.4), include the compact-interval upper bound from the cutoff and order comparison and the lower bound from narrow-wedge comparison and the narrow-wedge Airy$_2$ limit cited in Appendix C.2. Separately link the uniform linear upper-envelope comparison with stationary profiles in §3.5.

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); (3.6), p. 138; Theorem 3.9, (3.28), pp. 147–148, and the comparison with shifted stationary profiles, p. 148; Appendix C.2, Lemmas C.2–C.3, pp. 189–190, and (C.4)–(C.5), pp. 190–191 and following. The lower tail in the proof of (C.4) uses K. Johansson, *Discrete polynuclear growth and determinantal processes*, Comm. Math. Phys. 242 (2003), 277–329, MQR reference [34].
