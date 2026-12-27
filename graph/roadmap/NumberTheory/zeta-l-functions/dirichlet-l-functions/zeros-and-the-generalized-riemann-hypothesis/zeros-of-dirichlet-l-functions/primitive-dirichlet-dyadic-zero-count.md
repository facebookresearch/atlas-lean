# Dyadic zero count and local counts for primitive Dirichlet L-functions

Fix a primitive complex character $\chi$ of modulus $q>1$. Count zeros of $L(s,\chi)$ with multiplicity in the open critical strip and ordinate in $(a,b]$. For this fixed modulus and character the dyadic main term is

$$
N_\chi(T,2T)=\frac{T}{2\pi}\left(\log\frac{qT}{2\pi}+2\log2-1\right)+O_{q,\chi}(\log T)\quad(T\to+\infty).
$$

For some $A\ge1$ depending on the fixed modulus and character, $N_\chi(t,t+1)\le A\log(|t|+3)$ for every real $t$. Both estimates count analytic orders, not distinct points; neither assumes the ordinate avoids zeros in the final statement.

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Zeros in a window](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/window-zeros.md)
- [The open critical strip](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Count with multiplicity](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)

## Proof depends on

- [Reflection with multiplicity](primitive-dirichlet-zero-reflection.md)
- [Jensen’s formula](../../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Folded count at heights avoiding zeros](primitive-dirichlet-folded-zero-count.md)
- [Horizontal argument change and real zeros of an auxiliary function](primitive-dirichlet-horizontal-argument.md)
- [Signed window formula with right limits](primitive-dirichlet-signed-window-formula.md)
- [Effective Stirling estimate for the zero-counting phase](zero-counting-log-gamma-estimate.md)

## Expansion

Find a refereed argument for the unit-window bound as stated, including negative heights,
windows meeting the real axis and zeros on the endpoints.

## Sources

- A. R. Booker, *Artin’s conjecture, Turing’s method and the Riemann hypothesis*, Experimental Mathematics 15 (2006), [arXiv:math/0507502v1](https://arxiv.org/abs/math/0507502v1), §4, (4.1)–(4.6), for signed intervals, folding, the endpoint convention and the phase estimate.
- D. J. Platt, *Numerical Computations Concerning the GRH*, Mathematics of Computation 85 (2016), [arXiv:1305.3087v1](https://arxiv.org/abs/1305.3087v1), §1 and proof of Theorem 3.2, for the Dirichlet parameters.
- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet L-Functions*, Mathematics of Computation 90 (2021), [arXiv:2005.02989v1](https://arxiv.org/abs/2005.02989v1), (1.2) and the definition before Theorem 1.1 for the counting convention, §2 through (2.5), §4.1 and §5 through Proposition 5.2 for the horizontal argument.
- Anthropic, [formalized argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/RvMChi.lean#L24-L43).
- Anthropic, [formalized argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/MainTermChi.lean).
- Anthropic, [formalized argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/LocalCountChi.lean).
