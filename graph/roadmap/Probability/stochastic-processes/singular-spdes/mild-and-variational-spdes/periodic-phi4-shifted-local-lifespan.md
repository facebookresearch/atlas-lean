# Short-time control for the shifted periodic Φ⁴₂ remainder

Use the [shifted Wick powers](periodic-shifted-wick-powers.md) with start $0$ on the unit torus and fix real coefficients $a_0,a_1,a_2,a_3$ with $a_3>0$. Define, for $0\le j\le 3$,

$$
A_{3-j}(t)=\sum_{k=j}^{3}a_k\binom{k}{j}Z_0^{[k-j]}(t),\qquad F(v,A_t)=\sum_{j=0}^3 v^j A_{3-j}(t).
$$

Thus $A_0=a_3$. Use $\mathcal C^r$ for the periodic little Besov–Hölder space of the shifted-powers page. For $0<\alpha_0<1/3$ take $\beta,\gamma>0$ with $(\beta+\alpha_0)/2<\gamma<1/3$. For sufficiently small positive $\alpha<\alpha_0$ and $\alpha'$, the enhancement is measured by

$$
N_T=\max_{1\le k\le3}\ \,\sup_{0<s\le T}s^{(k-1)\alpha'}\|A_k(s)\|_{\mathcal C^{-\alpha}}.
$$

Given $T>0$, $N_T<\infty$, and $x\in\mathcal C^{-\alpha_0}$ with $\|x\|_{\mathcal C^{-\alpha_0}}\le R$ for $R>0$, there is a time $0<\tau\le T$ chosen using $R$ and $N_T$ (with the fixed parameters and horizon). On $(0,\tau]$ there is a unique mild remainder $v\in C((0,\tau],\mathcal C^\beta)$, satisfying

$$
v(t)=S(t)x-\int_0^t S(t-s)F(v(s),A_s)\,ds,\qquad
\sup_{0<t\le\tau}t^\gamma\|v(t)\|_{\mathcal C^\beta}\le1 .
$$

When $N_T\le1$, the theorem gives a lower bound on the available time of the form $\min\{T,[C(R+1)]^{-1/\vartheta}\}$ with $C,\vartheta>0$ independent of $R$. The full field is $X(t;x)=Z_0(t)+v(t)$, so it is the remainder, not the heat convolution, that starts at $x$. The polynomial drift is $-\sum_{k=0}^3a_k:X^k:$; the pure cubic case has $a_3=1$ and $a_0=a_1=a_2=0$.

## Depends on

- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md)
- [Da Prato–Debussche decomposition for the 2D dynamic $\Phi^4_2$ equation](da-prato-debussche-decomposition-for-2d-phi4.md) (the stationary-reference splitting; the shift in the initial datum is specified above)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct and resonant product estimates](../paracontrolled-distributions/bony-paraproduct-and-resonant-product-estimates.md) (positive-regularity functions times negative-regularity coefficients)

## Expansion

Record the time-weighted contraction with the shifted enhancements, using the heat estimate and the positive-times-negative Besov multiplication in Propositions A.5 and A.7. Retain the uniform choice of local time on balls of initial data in the weaker $\mathcal C^{-\alpha_0}$ space. Do not replace it by a lifespan controlled by the positive-regularity norm of the restarted remainder.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (1.1), (1.5)–(1.7), pp. 1204–1207; (3.1)–(3.6), Remark 3.1 and Definition 3.2, pp. 1210–1211; Theorem 3.3 and (3.7), pp. 1212–1213; Propositions A.5 and A.7, p. 1242.
