# Biggins' martingale convergence theorem for branching random walk

The additive martingale of a supercritical branching random walk has a
nondegenerate limit exactly under an $L\log L$ moment condition and a
condition on the drift of the size-biased spine.

Work in the setting of
[the additive martingale of a branching random walk](additive-martingale-of-a-branching-random-walk.md),
with offspring sequence $\mathcal L=(X_i)_{i=1}^{L}$,
$\langle\alpha,\mathcal L\rangle=\sum_{i=1}^{L}e^{-\alpha X_i}$ and
$m(\alpha)=\mathbb E\langle\alpha,\mathcal L\rangle$. Assume $m(0)=\mathbb EL>1$,
and let $q<1$ be the probability that some generation is empty. Let
$\alpha\in\mathbb R$ satisfy $m(\alpha)<\infty$, and assume that

$$D(\alpha)=\mathbb E\sum_{i=1}^{L}X_ie^{-\alpha X_i}$$

exists as a Lebesgue integral and is finite. Let $W(\alpha)$ be the
almost-sure limit of the martingale
$W_n(\alpha)=m(\alpha)^{-n}\sum_{|\sigma|=n}e^{-\alpha S(\sigma)}$. With
$\log^+x=\max(\log x,0)$ for $x>0$ and $0\log^+0=0$, the following are
equivalent:

1. $\mathbb P[W(\alpha)=0]=q$;
2. $\mathbb P[W(\alpha)=0]<1$;
3. $\mathbb E[W(\alpha)]=1$;
4. $\mathbb E\big[\langle\alpha,\mathcal L\rangle\log^+\langle\alpha,\mathcal L\rangle\big]<\infty$
   and $-\alpha D(\alpha)/m(\alpha)<\log m(\alpha)$.

In particular, if condition 4 fails, then $W(\alpha)=0$ almost surely.

## Proof sketch

Condition 3 implies condition 2, and conditions 1 and 2 are equivalent by
the zero-one property of Galton–Watson processes for inherited events.
Under the [size-biased law with its spine](size-biased-branching-random-walk-and-its-spine.md),
the spine position satisfies $S(v_n)/n\to D(\alpha)/m(\alpha)$, and
$W_{n+1}(\alpha)\ge e^{-\alpha S(v_n)}m(\alpha)^{-n-1}\langle\alpha,\widehat{\mathcal L}_{n+1}\rangle$
with independent factors. If the drift condition fails, the first factor
has $\limsup$ equal to $\infty$ (by the strong law, or by the Chung–Fuchs
theorem when equality holds); if the moment condition fails, the identity
$\mathbb E\log^+\langle\alpha,\widehat{\mathcal L}\rangle=m(\alpha)^{-1}\mathbb E[\langle\alpha,\mathcal L\rangle\log^+\langle\alpha,\mathcal L\rangle]$
and Borel–Cantelli give superexponential bursts. Either way
$\limsup_nW_n(\alpha)=\infty$ almost surely under the size-biased law, so
$W(\alpha)=0$ almost surely. If condition 4 holds, conditioning on the
size-biased offspring of the spine bounds the conditional expectation of
$W_n(\alpha)$ by two convergent series; Fatou's lemma gives
$\liminf_nW_n(\alpha)<\infty$, the size-biased martingale $1/W_n(\alpha)$
then forces convergence, and the
[martingale-density dichotomy](../galton-watson-process/dichotomy-lemma-for-a-nonnegative-martingale-den.md)
gives $\mathbb E[W(\alpha)]=1$.

## Depends on

- [The additive martingale of a branching random walk](additive-martingale-of-a-branching-random-walk.md)

## Proof depends on

- [The size-biased branching random walk and its spine](size-biased-branching-random-walk-and-its-spine.md)
- [Decomposition and dichotomy for martingale densities](../galton-watson-process/dichotomy-lemma-for-a-nonnegative-martingale-den.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Lln ae and L1](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md): the strong law of large numbers for independent, identically distributed, integrable real random variables.
- Chung–Fuchs theorem: a random walk on $\mathbb R$ with integrable mean-zero steps is recurrent.
- Zero-one property of Galton–Watson processes: an inherited event has probability $q$ or $1$.

## Remarks

The source's claims beyond the statement above. The hypotheses are slightly
weaker than those of Biggins (1977), Lemma 5, and the proof is modelled on
the proof of [the Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md)
by Lyons, Pemantle and Peres (1995) (Lyons 1997, arXiv version, p. 2).

## Sources

- R. Lyons, "A simple path to Biggins' martingale convergence for branching random walk", in K. B. Athreya and P. Jagers (eds.), *Classical and Modern Branching Processes*, IMA Volumes in Mathematics and its Applications 84, Springer, New York (1997), 217–222 (not read; unverified); arXiv version arXiv:math/9803100v1, <https://arxiv.org/abs/math/9803100v1>, p. 2, Biggins' Theorem and the first remark after it; proof on pp. 2–5 (page numbers of the arXiv version). That text defines $m'(\alpha)$ on p. 1 as the integral $D(\alpha)$ itself, but its equations (3) and (4) and its proof of the theorem on p. 4 use $m'(\alpha)=-D(\alpha)$, the derivative of $m$; read that way, the second condition of (iv), $\alpha m'(\alpha)/m(\alpha)<\log m(\alpha)$, is the condition stated above, which corrects the sign of the definition on p. 1.
- J. D. Biggins, "Martingale convergence in the branching random walk", *Journal of Applied Probability* 14 (1977), 25–37, <https://doi.org/10.2307/3213258> (not read; unverified) (original reference).
- Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer (2015), Chapter 3, <https://doi.org/10.1007/978-3-319-25372-5> (not read; unverified).
