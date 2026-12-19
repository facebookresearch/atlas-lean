# The time-weighted controlled remainder for the 3D cubic equation

For the equation with drift $-u^3$, use $P_t=e^{t\Delta}$ and the signed Duhamel operator $I=-H$, where $H g(t)=\int_0^tP_{t-s}g(s)\,ds$. For an enhanced datum $\mathbf X$ with positive-integral coordinates $(X,Y,V,D,A,B)$, write $Y=X^{\diamond 2}$ for the second coordinate and $W=I(X^{\diamond 3})=-V$ for the signed integrated cubic coordinate. Write $B_<(f,g)=I(f\prec g)$, with the spatial Bony paraproduct $\prec$.

For $z\in(1/2,2/3)$ use $c^{-z}(\mathbb T^3)$, the closure of $C^\infty$ in $\mathcal C^{-z}=B^{-z}_{\infty,\infty}$. For $T>0$ take $\Phi,\Phi'\in C([0,T];c^{-z}(\mathbb T^3))$ for the norm-continuous trace version of the construction. All positive-time spatial norms below are the Besov–Hölder norms. The remainder of the pair is

$$
\Phi^\sharp=\Phi-W-3B_<(\Phi',Y).
$$

Use $L=(\delta,\gamma,\kappa,a,b,c,d,\eta)\in[0,1]^8$ with $2b\le a$ and $2d\le c$. A pair is controlled in the sense of Definition 3.3 when the quantities below are finite. Here $\|\cdot\|_r$ is the spatial $\mathcal C^r$ norm, the single-time suprema range over $0<t\le T$, and the increment suprema over $0<s<t\le T$:

$$
\begin{aligned}
N_1(F)={}&\sup_t\left(t^{(1+\delta+z)/2}\|F_t\|_{1+\delta}
+t^{1/4+(\gamma+z)/2}\|F_t\|_{1/2+\gamma}
+t^{(\kappa+z)/2}\|F_t\|_\kappa\right)\\
&+\sup_{s<t}s^{(z+a)/2}\frac{\|F_t-F_s\|_{a-2b}}{(t-s)^b},\\
N_2(G)={}&\sup_t t^{(\eta+z)/2}\|G_t\|_\eta
+\sup_{s<t}s^{(z+c)/2}\frac{\|G_t-G_s\|_{c-2d}}{(t-s)^d}.
\end{aligned}
$$

The requirements are $N_1(\Phi^\sharp)<\infty$ and $N_2(\Phi')<\infty$. For two pairs their controlled distance is $N_1(\Phi_1^\sharp-\Phi_2^\sharp)+N_2(\Phi_1'-\Phi_2')$, using the remainders with respect to their respective data when comparing two data sets. For fixed $\mathbf X$ denote the class by $\mathcal D_{T,\mathbf X}^L$.

## Depends on

- [The six-component enhanced data for the 3D cubic equation](enhanced-data.md)
- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct and resonant product](../bony-paraproduct-and-resonant-product-estimates.md)
- [Heat semigroup and parabolic Schauder estimates](../parabolic-schauder-estimates-in-besov-spaces.md)
- [Paracontrolled distributions and multiplication](../paracontrolled-distributions-and-multiplication.md)

## Proof depends on

None.

## Expansion

Link the exact completed time-weighted spaces and the smooth-data continuity of the signed Duhamel–paraproduct terms used in this class. Record the norm-continuous heat trace on the smooth closure in the negative Besov norm; on the full Besov space, use a strictly weaker norm for the trace. Distinguish the weights and time-integrated paraproduct from the unweighted spatial class.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): §2.2, (8), p. 7 for $I=-H$; Ansatz 2.11 and (12), p. 10; §3, Notation 3.1, p. 12; Definition 3.3 and Remark 3.4, p. 13.
- M. Gubinelli, P. Imkeller and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, [published edition](https://doi.org/10.1017/fmp.2015.2); §2.3, Lemma 2.4 and the following smooth-closure argument, pp. 15–17; §3, Definition 3.6, p. 24, for the general paracontrolled ansatz; Appendix A.7–A.8, pp. 66–67, for heat smoothing and the small-time behavior on smooth inputs.
