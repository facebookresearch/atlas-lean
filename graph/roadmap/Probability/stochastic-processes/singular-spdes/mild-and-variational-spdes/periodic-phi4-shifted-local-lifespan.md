# Short-time control for the shifted periodic Φ⁴₂ remainder

On the unit torus use $S(t)=e^{t(\Delta-1)}$ and the smooth-completion periodic Besov–Hölder spaces $\mathcal C^r$. Fix $a_3>0$ and $0<\alpha_0<1/3$. Take $\beta,\gamma>0$ with $(\beta+\alpha_0)/2<\gamma<1/3$, $0<\alpha<\min\{\alpha_0,\beta\}$ sufficiently small that $(\alpha+\beta)/2+2\gamma<1$, and $0<\alpha'<\gamma$.

For $T>0$ let $A_1\in C([0,T],\mathcal C^{-\alpha})$ and $A_2,A_3\in C((0,T],\mathcal C^{-\alpha})$ be deterministic coefficient paths, and set $A_0=a_3$. Define $F(v,A_t)=\sum_{j=0}^3 v^j A_{3-j}(t)$ using the continuous Besov product of $\mathcal C^\beta$ with $\mathcal C^{-\alpha}$, extending multiplication of smooth functions. Measure the coefficient paths by

$$
N_T=\max_{1\le k\le3}\ \,\sup_{0<s\le T}s^{(k-1)\alpha'}\|A_k(s)\|_{\mathcal C^{-\alpha}}.
$$

Given $N_T<\infty$ and $x\in\mathcal C^{-\alpha_0}$ with $\|x\|_{\mathcal C^{-\alpha_0}}\le R$ for $R>0$, there is a time $0<\tau\le T$ chosen using $R$ and $N_T$ (with the fixed parameters and horizon). On $(0,\tau]$ there is a unique mild remainder $v\in C((0,\tau],\mathcal C^\beta)$, satisfying

$$
v(t)=S(t)x-\int_0^t S(t-s)F(v(s),A_s)\,ds,\qquad
\sup_{0<t\le\tau}t^\gamma\|v(t)\|_{\mathcal C^\beta}\le1 .
$$

When $N_T\le1$, the theorem gives a lower bound on the available time of the form $\min\{T,[C(R+1)]^{-1/\vartheta}\}$ with $C,\vartheta>0$ independent of $R$. The integral is the time integral of the semigroup acting on the Besov-valued drift as in (3.6).

For the stochastic quantization equation the coefficient paths above are almost surely realized by the [shifted Wick fields](periodic-shifted-wick-powers.md) started at zero: with real $a_0,a_1,a_2$ and the fixed $a_3$, set

$$
A_{3-j}(t)=\sum_{k=j}^{3}a_k\binom{k}{j}Z_0^{[k-j]}(t),\qquad 0\le j\le 3.
$$

The polynomial drift is $-\sum_{k=0}^3a_k:X^k:$; the pure cubic case is $a_3=1$, $a_0=a_1=a_2=0$. The full field is $X(t;x)=Z_0(t)+v(t)$, with the rough initial datum in $v$ and zero initial datum in $Z_0$.

## Depends on

- [Heat semigroup in Besov spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md) (semigroup notation and mild Duhamel integral)
- [Bony paraproduct and resonant product](../paracontrolled-distributions/bony-paraproduct-and-resonant-product-estimates.md) (interpretation of a positive-regularity function times a negative-regularity coefficient)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct and resonant product estimates](../paracontrolled-distributions/bony-paraproduct-and-resonant-product-estimates.md) (positive-regularity functions times negative-regularity coefficients)

## Expansion

Record the time-weighted contraction with the shifted enhancements, using the heat estimate and the positive-times-negative Besov multiplication in Propositions A.5 and A.7. Retain the uniform choice of local time on balls of initial data in the weaker $\mathcal C^{-\alpha_0}$ space. Do not replace it by a lifespan controlled by the positive-regularity norm of the restarted remainder.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (1.1), (1.5)–(1.7), pp. 1204–1207; (3.1)–(3.6), including the path and norm discussion after (3.3), Remark 3.1 and Definition 3.2, pp. 1210–1211; Theorem 3.3 and (3.7), pp. 1212–1213; Propositions A.5 and A.7, p. 1242.
