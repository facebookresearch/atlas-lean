# The six-component enhanced data for the 3D cubic equation

Let $P_t=e^{t\Delta}$ be the heat semigroup on $\mathbb T^3$ and use the positive Duhamel integral

$$
H g(t)=\int_0^tP_{t-s}g(s)\,ds.
$$

Use the fixed Littlewood–Paley decomposition of §2.1 and its resonant product $\circ$. For a path $X\in C([0,T];C(\mathbb T^3))$ with a regular lift in the ambient spaces below, and real $a,b$, put $Y=X^2-a$ and $V=H(X^3-3aX)$. Its renormalized lift in the convention of (7) is

$$
R_{a,b}X=\bigl(X,\,Y,\,V,\,V\circ X,\,(HY)\circ Y-b,\,V\circ Y-3bX\bigr).
$$

For the signed version of the same lift, write $I=-H$ and $b_I=-b$: use $I$ in place of $H$ in the six displayed coordinates and $b_I$ in place of $b$. In that notation the fifth and sixth coordinates are $(IY)\circ Y-b_I$ and $I(X^3-3aX)\circ Y-3b_I X$. We use (7) for the labels $(a,b)$ of the positive lift and §3.2 for the signed mixed-product convention.

For a path $g$ with values in $\mathcal C^\beta=B^\beta_{\infty,\infty}(\mathbb T^3)$ use the norm

$$
\sup_{0<t\le T}t^\nu\|g(t)\|_{\mathcal C^\beta}+\sup_{0<s<t\le T}s^\nu\frac{\|g(t)-g(s)\|_{\mathcal C^\beta}}{(t-s)^\eta}.
$$

Write $C_T^{\nu,\eta,\beta}$ for the closure of smooth-in-time paths in this norm when $\nu>0$. Write $C_T^{\eta,\beta}$ for the unweighted space of $\eta$-Hölder paths with values in $\mathcal C^\beta$, with the supremum of the path norm and the time Hölder seminorm. In the first four factors below the paths are unweighted; the last two factors allow a weight at the initial time. For $T>1$, $0<4\delta'<\delta$ and $\nu>0$, the rough-data space of Definition 2.15 is the closure of the regular lifts in the product topology of

$$
C_T^{\delta',-1/2-\delta}\times C_T^{\delta',-1-\delta}\times C_T^{\delta',1/2-\delta}\times C_T^{\delta',-\delta}
$$

and the two factors

$$
C_T^{\nu,\delta',-\delta}\times C_T^{\nu,\delta',-1/2-\delta}.
$$

Denote this space by $\mathcal X_T$, with the regularity parameters understood, and use the product-norm distance. A rough datum carries six coordinates; the resonant products in them are not asserted to exist by multiplying the first coordinates of an arbitrary rough datum.

## Depends on

- [Littlewood–Paley blocks and Besov–Hölder spaces](../littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct and resonant product](../bony-paraproduct-and-resonant-product-estimates.md)
- [Heat semigroup and parabolic Schauder estimates](../parabolic-schauder-estimates-in-besov-spaces.md)

## Proof depends on

None.

## Expansion

Link the weighted Besov path completions and the regular-to-rough interpretation of the lifted resonant components at the initial time.

## Sources

- R. Catellier and K. Chouk, *Paracontrolled distributions and the 3-dimensional stochastic quantization equation*, Ann. Probab. 46 (2018), 2621–2679, [DOI](https://doi.org/10.1214/17-AOP1235); locators refer to the [24 April 2017 journal manuscript](https://www.e-publications.org/ims/submission/AOP/user/submissionFile/17619?confirm=020c7c2c): (7), p. 3, §2.1, pp. 4–6, and §2.3, Definition 2.15 and Remarks 2.16–2.17, pp. 11–12; (8), p. 7, for $I=-H$, and the opening of §3.2, p. 16, for the signed subtraction.
