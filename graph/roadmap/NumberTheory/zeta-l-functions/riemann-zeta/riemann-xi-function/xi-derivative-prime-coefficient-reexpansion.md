# Reexpansion of the xi-derivative prime coefficients

Write $\ell_T=\log(T/(2\pi))$ and $B_T=\ell_T/2+i\pi/4$. For positive integers $n$ let $\Omega(n)$ count prime factors with multiplicity, let $\Lambda$ be the von Mangoldt function, and let $*$ denote Dirichlet convolution. Put

$$
C(n;B)=-\Lambda(n)+\sum_{0\le j<\Omega(n)} B^{-j-1}[(\Lambda\cdot\log)*\Lambda^{*j}](n).
$$

For all sufficiently large $T$, all $0\le x\le1/2$, and all $n\ge1$, the difference $C(n;B_T+x)-C(n;B_T)$ is an absolutely convergent series $\sum_{r\ge1} e_r(T,n)x^r$. The $e_r(T,1)$ vanish. There are constants $A,\rho_0$ with $\rho_0\ge0$ such that for all sufficiently large $T$, every $r\ge1$ and $2\le y\le e^{\ell_T}$, the following hold with $u=\rho_0/\ell_T$:

$$
\begin{aligned}
\sum_{1\le n\le y}|e_r(T,n)|/\sqrt n&\le A u^r\sqrt y\,\ell_T,\\
\sum_{1\le n\le y}|e_r(T,n)|^2&\le A u^{2r} y\,\ell_T^2,\\
\sum_{1\le n\le y}|e_r(T,n)|^2/n&\le A u^{2r}\ell_T^2(1+\log y).
\end{aligned}
$$

## Depends on

- [Prime coefficient at a complex parameter](prime-coefficients/prime-coefficient.md)
- [Complex base point at height $T$](prime-coefficients/complex-base-point.md)

## Proof depends on

- [Negative-binomial series in a normed division ring](prime-coefficients/negative-binomial-series.md)
- [Summing a finite family of series](prime-coefficients/finite-family-of-series.md)
- [Coefficients of the shift at the xi base point](prime-coefficients/shift-coefficients.md)
- [Power-of-two bound for binomial coefficients](prime-coefficients/binomial-bound.md)
- [Polynomial of von Mangoldt convolution powers](prime-coefficients/convolution-polynomial.md)

## Expansion

The following steps still need proof links. In the bounds, use the source's
choices $K=\log 4+4$, $A=\exp(64)+2$, $\rho_0=4$ and
$T_0=2\pi\exp(128\exp(1)K+2)$.

1. For $\ell_T\ge2$ and $0\le x\le1/2$, expand each inverse power at the ratio
   $-x/B_T$. Sum over $j<\Omega(n)$ and remove the degree-zero term. Identify
   the remaining coefficients with the stated shift coefficients and check
   $n=1$ separately ([`eGen_one`, `eGen_block_eq`, `eGen_expand`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L78-L149)).
2. With $t=2/|B_T|$, bound $|e_r(T,n)|$ by $t^r\log(n)F_t(n)$, where $F_t$
   is the convolution polynomial. For real $v\ge0$ with $tv\le4$ and
   $32\exp(1)Kt\le1$, link the estimate $\sum_{1\le n\le e^v} F_t(n)^2/n\le A$.
   Then for $T\ge T_0$, $r\ge1$ and $2\le y\le e^{\ell_T}$, establish the bound
   $\sum_{1\le n\le y}|e_r(T,n)|^2/n\le A(4/\ell_T)^{2r}\log^2 y$ ([`norm_eGen_le`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L153-L173),
   [`sum_Fmaj_sq_div_le`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Upper.lean#L139-L141),
   [`sum_norm_eGen_sq_div_le`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L178-L228)).
3. Obtain all three bounds with the same constants and height threshold,
   independently of $r$ and $y$ ([`eGen_H1`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L278-L279),
   [`eGen_H2`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L253-L254) and
   [`eGen_H3`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L232-L233)).

For the Gram matrix application, take real $T>0$ and $\lambda$ with $L=\lambda\ell_T>0$,
$\tau_k=T+2\pi k/L$ and integers $0\le k,l<\lfloor LT/(2\pi)\rfloor$.
Check that $x=\tfrac12\log(\tau_{kl}/T)$, with $\tau_{kl}=(\tau_k+\tau_l)/2$,
lies in $[0,1/2]$. Keep the imaginary part $\pi/4$ in $B_T+x$; the real base
$\ell_T/2$ belongs to a different family.

## Sources

Anthropic, *formal-math*, Zeta23 (2026). The [audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L227)
reports checks of [six named xi-derivative results](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L17),
not a separate check naming `xiReexpansion` or the intermediate results above.
The Zeta23 declarations are cited for their statements only, not as settling the proofs.

- Constants [`KM`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Abel.lean#L29), [`CF`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Upper.lean#L70) and [`T0re`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L38); the witnesses in [`xiReexpansion_eXi`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Reexpansion.lean#L29-L39).

- [Grid parameters `L`, `hgrid`, `d`, `tau`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Defs.lean#L199-L219), [`tauStar`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Defs.lean#L137-L138) and [`deltaKL`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Transfer/Inputs.lean#L32-L33).
- [`Lstar_eq_LT_add` and `deltaKL_mem`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Transfer.lean#L442-L490); [`xiCoeffFamily` and `wCoeffFamily`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Statement.lean#L174-L178).

- [The coefficients and their complex base point](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Defs.lean#L74-L89)
- [Reexpansion and its three uniform bounds](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Transfer/Inputs.lean#L47-L70)
- [Reexpansion at the xi-derivative base point](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Reexpansion.lean#L26-L47)
