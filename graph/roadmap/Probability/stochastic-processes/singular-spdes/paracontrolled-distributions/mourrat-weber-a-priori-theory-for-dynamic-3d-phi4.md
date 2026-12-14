# Mourrat–Weber a priori theory for dynamic 3D $\Phi^4_3$

Mourrat and Weber decompose the renormalized solution into explicit stochastic diagrams and two remainders, then prove a unit-time bound on those remainders that is independent of the initial condition.

Fix $m\in\mathbb R$ and a small $\varepsilon>0$; this $\varepsilon$ is the regularity-loss parameter denoted $\kappa$ on the local and global pages. Write $\prec$, $\circ$, and $\succ$ for Bony's paraproduct, resonant product, and reverse paraproduct, and let $\mathcal I$ be convolution with the massless heat semigroup from time $0$.

For a mollification scale $\delta>0$, let $Z_\delta$ solve

$$
(\partial_t-\Delta)Z_\delta=\xi_\delta.
$$

Assume that $Z_\delta(0)$ is independent of the future noise, has zero spatial mean, and has the centered stationary Gaussian law of the massless heat equation in every nonzero Fourier mode.

Let $C_\delta^{(i)}:=c_i^\delta$ be the same two renormalization constants denoted $c_i^\delta$ on the local well-posedness page. Define

$$
\begin{aligned}
V_\delta&:=Z_\delta^2-C_\delta^{(1)},
&Y_\delta&:=\mathcal I\bigl(Z_\delta^3-3C_\delta^{(1)}Z_\delta\bigr),
&U_\delta&:=\mathcal I(V_\delta),\\
R_{31,\delta}&:=Y_\delta\circ Z_\delta,
&R_{32,\delta}&:=Y_\delta\circ V_\delta-3C_\delta^{(2)}Z_\delta,
&R_{22,\delta}&:=U_\delta\circ V_\delta-C_\delta^{(2)}.
\end{aligned}
$$

The six enhanced-noise diagrams $Z,V,Y,R_{31},R_{32},R_{22}$ are the limits of these mollified expressions as $\delta\downarrow0$. With $U:=\mathcal I(V)$, their spatial regularities in $B^\alpha_{\infty,\infty}$ are

$$
\begin{array}{c|cccccc}
\text{diagram} & Z & V & Y & R_{31} & R_{32} & R_{22}\\
\hline
\alpha & -\frac12-\varepsilon & -1-\varepsilon & \frac12-\varepsilon & -\varepsilon & -\frac12-\varepsilon & -\varepsilon
\end{array}
$$

A number $K\ge1$ bounds the six limiting diagrams in the displayed spatial norms uniformly on $[0,1]$ and also bounds the time seminorm

$$
\sup_{0\le s<t\le1}\frac{\|Y(t)-Y(s)\|_{B^{1/4-\varepsilon}_{\infty,\infty}}}{|t-s|^{1/8}}.
$$

Set $X=Z-Y+v+w$. With $[\prec,\circ](f,g,h):=(f\prec g)\circ h-f(g\circ h)$, define

$$
\begin{aligned}
\operatorname{com}_1(v,w)(t):={}&e^{t\Delta}v_0
-3\int_0^t e^{(t-s)\Delta}\bigl((v+w-Y)\prec V\bigr)(s)\,ds\\
&+3\bigl((v+w-Y)\prec U\bigr)(t).
\end{aligned}
$$

$$
\operatorname{com}_2(v,w):=[\prec,\circ]\bigl(-3(v+w-Y),U,V\bigr),
\qquad
\operatorname{com}(v,w):=\operatorname{com}_1(v,w)\circ V+\operatorname{com}_2(v,w).
$$

The coefficients in the lower-order polynomial $P(r)=a_0+a_1r+a_2r^2$ are

$$
\begin{aligned}
a_0={}&m(Z-Y)+Y^3-3\bigl((Z\prec Y^2+Z\succ Y^2)+Z\circ(Y\circ Y)+2YR_{31}+2[\prec,\circ](Y,Y,Z)\bigr)\\
&\quad -9YR_{22}+3R_{32},\\
a_1={}&m+6\bigl((Y\prec Z+Y\succ Z)+R_{31}\bigr)-3Y^2+9R_{22},\\
a_2={}&-3Z+3Y.
\end{aligned}
$$

For $r=v+w$, set

$$
F(r):=-3(r-Y)\prec V,
$$

$$
G(v,w):=-r^3-3\operatorname{com}(v,w)-3w\circ V-3(r-Y)\succ V+P(r).
$$

For a damping parameter $c\ge0$, the split system on $[0,1]$ is

$$
(\partial_t-\Delta)v=F(v+w)-cv,
\qquad
(\partial_t-\Delta)w=G(v,w)+cv,
$$

with prescribed $(v_0,w_0)$. These are Mourrat and Weber's equations (1.22)–(1.23), using the commutator (1.14). Their Theorem 2.1 gives a unique maximal solution on $[0,T^*)$ for a maximal time $T^*\in(0,1]$.

**Theorem (Mourrat–Weber global existence and a priori bound, Theorem 1.1).** Let $p\ge24$ and let $\varepsilon>0$ be sufficiently small. There is a constant $c_0<\infty$ depending only on $p$, and there are constants $C,q<\infty$ depending on $p$, $\varepsilon$, and the fixed mass $m$, such that the following holds. If $c=c_0K^{30p}$, $v_0=0$, and $w_0\in B^{-3/5}_{\infty,\infty}$, then the system has a unique solution on $[0,1]$ in Mourrat and Weber's time-weighted paracontrolled solution class. For every $0<t\le1$,

$$
\|v(t)\|_{B^{-3\varepsilon}_{2p,\infty}}\le CK^q,
\qquad
\|w(t)\|_{L^{3p-2}}\le \frac{CK^q}{\sqrt t}.
$$

In particular, these bounds do not depend on $w_0$.

This node covers the source-specific construction and the estimates needed to turn local well-posedness into the initial-data-independent bound for the dynamic $\Phi^4_3$ model.

## Depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)
- [Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts](gip-commutator-lemma-for-resonant-products.md)

## Proof depends on

- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Weakly singular convolution Gronwall lemma](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/weakly-singular-convolution-gronwall-lemma.md)
- [Superlinear integral decay comparison](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/superlinear-integral-decay-comparison.md)

## Expansion

Decompose the Mourrat–Weber a priori theory into precise pages for:

1. the six diagrams of Table 1, their regularities, their renormalized approximations, and the spatial and temporal bounds in Theorem 1.1;
2. the decomposition $X=Z-Y+v+w$, the commutator (1.14), the coupled system (1.22)–(1.23), and Theorem 2.1's maximal local solution;
3. Theorem 3.1's damped a priori estimates on $v$;
4. Theorem 4.1's time-increment estimate on $w$;
5. Theorem 5.1 and Corollary 5.2's higher-Besov regularity estimates on $w$;
6. Theorem 6.1's cubic energy estimate for even $p\ge24$;
7. Lemma 7.2 and Theorem 7.1's initial-data-independent estimate on $[0,T^*)$; and
8. the uniform moment bounds (1.25)–(1.26) for the massive diagrams that permit the iteration yielding (1.27).

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Theorem 1.1, Table 1, equations (1.14) and (1.17)–(1.26), Theorems 2.1, 3.1, 4.1, 5.1, 6.1, and 7.1, Corollary 5.2, and Lemma 7.2, [Springer](https://doi.org/10.1007/s00220-017-2997-4).
