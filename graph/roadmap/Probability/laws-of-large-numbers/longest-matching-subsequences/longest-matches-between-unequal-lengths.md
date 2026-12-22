# Longest exact matches between unequal lengths

Let the letters in two independent sequences be i.i.d. with a common distribution $q$ on a finite or countable alphabet. Put $p=\sum_a q_a^2\in(0,1)$, $s_3=\sum_a q_a^3$, and $x=\log_{1/p}(1/s_3)\in(3/2,2]$. Let $M(n_1,n_2)$ be the longest exact contiguous match between the two prefixes of lengths $n_1\le n_2$, with independent starting indices as for the [equal-length statistic](longest-match-shifts/longest-match.md).

Suppose $n_2\to\infty$ and $\log n_1/\log n_2\to\kappa$. If $x<2$ assume $\kappa\ge(2-x)/(x-3/2)$; if $x=2$ assume $\kappa>0$. Then almost surely

$$\frac{M(n_1,n_2)}{\log_{1/p}(n_1n_2)}\longrightarrow 1.$$

The balance condition controls matches that share a block in the shorter word. This statement is for i.i.d. letters; it does not replace the [equal-length Markov-chain theorem](erdos-renyi-law-with-shifts-for-finite-markov-chains.md).

## Depends on

- [I.i.d. letters from index 1](iidletters.md)
- [Longest Match](longest-match-shifts/longest-match.md)
- [Match probability](longest-match-shifts/match-prob.md)

## Proof depends on

- [Functions of disjoint blocks of independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [First moment method](../../../Combinatorics/probabilistic-combinatorics/first-and-second-moment-methods/measure-real-one-le-le-integral.md)
- [Second moment method](../../../Combinatorics/probabilistic-combinatorics/first-and-second-moment-methods/measure-real-eq-zero-le-variance-div-sq.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Proof

For the upper estimate, the probability of any length-$m$ match is at most $n_1n_2p^m$. For the lower estimate, divide the two prefixes into $u=\lfloor n_1/m\rfloor$ and $v=\lfloor n_2/m\rfloor$ disjoint length-$m$ blocks, respectively. The number $Z$ of matching block pairs has mean $uvp^m$. Nonidentical indicators sharing neither block are independent; those sharing one block have joint expectation $s_3^m$. The diagonal contributes at most $\mathbb E Z$ to the variance. Hence

$$\mathbb P(Z=0)\le (uvp^m)^{-1} + (u^{-1}+v^{-1})(s_3/p^2)^m.$$

With $m=\lfloor(1-\varepsilon)\log_{1/p}(n_1n_2)\rfloor$ for $0<\varepsilon<1$, the first term decays by a power of $n_2$. For the second term use $s_3=p^x$. When $x<2$, the stated balance condition gives $2-x\le\kappa(x-3/2)$, hence $(2-x)(1+\kappa)-\kappa\le-\kappa/2<0$. This strict decay holds at the balance endpoint as well. If $x=2$ the factor $(s_3/p^2)^m$ equals $1$ and $\kappa>0$ gives decay directly. Polynomial decay dominates the logarithmic block-length factors. The upper bound likewise decays by a power of $n_2$ at $m=\lceil(1+\varepsilon)\log_{1/p}(n_1n_2)\rceil$.

For almost-sure interpolation, take $0<\kappa_-<\kappa$ close enough that $(2-x)(1+\kappa_-)<\kappa_-$. This is the strict inequality used by the probability bounds, not the stronger balance condition of the statement. If $\kappa<1$, choose $\kappa_+\in(\kappa,1]$ close to $\kappa$; if $\kappa=1$, take $\kappa_+=1$, which is still an upper bracket since $n_1\le n_2$. Along geometric $n_2=\lfloor\gamma^j\rfloor$ with $\gamma>1$, apply the bounds to rectangles with $n_1$ given by the corresponding powers. The failure probabilities are summable. For intervening sizes, monotonicity in each argument brackets the statistic between the lower rectangle at the preceding geometric point and the upper rectangle at the following point. After division by $\log_{1/p}(n_1n_2)$ the exponent brackets contribute only the ratios $(1+\kappa_\pm)/(1+\kappa)$ in the limit. Let the brackets shrink through countably many choices and let $\varepsilon\downarrow0$.

## Sources

- R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Adv. Math. **55** (1985), 13–23, §4, equation (12), p. 22 (unequal lengths). The balance condition immediately before (12) uses a non-strict inequality for $x<2$, including equality, and a strict $0<\kappa$ when $x=2$. The displayed definition of $x$ there omits the reciprocal of $s_3$; the reciprocal gives the stated positive range and the identity $s_3=p^x$ used above. <https://doi.org/10.1016/0001-8708(85)90003-9> ([author-hosted copy, p. 22](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-058.pdf#page=10)).
