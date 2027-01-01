# Shahidi’s local coefficient for split G₂ at a finite place

Use the finite-place split $G_2$ setup of the Whittaker integral stabilization lemma, with the compatible representative $w$, the operator $A(s)$, and all hypotheses of the meromorphic proportionality lemma, including that $s\mapsto\Lambda'_{-s}(A(s)f_s)$ is not identically zero for some flat section $f_s$. The inducing functional $\ell$ is the same on both copies of $E$: in the source Whittaker model $W_e(m)=\ell(\sigma(m)e)$ it is evaluation at the identity, and after transport to the target model $m\mapsto W_e(w^{-1}mw)$ it is still evaluation at the identity. The compatibility condition is $\chi(wuw^{-1})=\chi(u)$ for $u\in U_M(F)$. With the single fixed Haar measure $dn$ on $N(F)$, the two normalizations are

$$
\begin{aligned}
\Lambda_s(f_s)&=\lim_{j\to\infty}\int_{N_j}\ell\bigl(f_s(w^{-1}n)\bigr)\chi(n)^{-1}\,dn,\\
\Lambda'_{-s}(h_{-s})&=\lim_{j\to\infty}\int_{N_j}\ell\bigl(h_{-s}(w^{-1}n)\bigr)\chi(n)^{-1}\,dn,
\end{aligned}
$$

where the limits are eventual values and $h_{-s}\in I(-s,\sigma^w)$. For the fixed representative and measure, Shahidi’s local coefficient $C_\chi(s,\sigma)$ is the unique meromorphic function of $s$ such that for every flat section $f_s\in I(s,\sigma)$, meaning that $f_s|_K$ does not depend on $s$,

$$
\Lambda_s(f_s)=C_\chi(s,\sigma)\,\Lambda'_{-s}\bigl(A(s)f_s\bigr).
$$

Here $A(s)f_s$ is evaluated by meromorphic continuation on flat sections in the compact model. The equality is an identity of meromorphic functions, not a pointwise quotient at parameters where the composed functional vanishes or has a pole.

## Depends on

- [Whittaker functionals over a nonarchimedean local field](local-whittaker-functional.md)
- [Stabilization of the local Whittaker integral for split G₂](g2-whittaker-integral-stabilization.md)
- [Meromorphic proportionality of split G₂ Whittaker functionals](g2-local-coefficient-proportionality.md)

## Proof depends on

None.

## Sources

- F. Shahidi, “Functional equation satisfied by certain L-functions”, Compositio Mathematica 37 (1978), 171–207, Numdam: CM_1978__37_2_171_0, §3, equations (3.2)–(3.4), pp. 183–185; §5, Theorem 5.5, p. 202.
