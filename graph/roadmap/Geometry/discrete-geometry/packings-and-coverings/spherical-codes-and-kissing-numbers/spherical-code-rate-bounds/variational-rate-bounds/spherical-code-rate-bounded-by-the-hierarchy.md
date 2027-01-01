# Spherical code rate bounded by the interlacing hierarchy, as a statement

This is the statement that, for every $0<s<1$ and every level $r$, the [asymptotic spherical code rate](../spherical-code-maximum-and-rate.md) satisfies $R(s)\le L_r(s)$, where $L_r(s)$ is the infimum of $\Phi$ over the level-$r$ interlacing arrays with $s<2\Gamma$, as the [interlaced objectives](interlaced-spherical-code-objectives.md) page defines it. The source writes $R_{\rm sph}$ for the rate, and $\kappa_r$ for the level rate with the infimum taken under the non-strict constraint $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the consequence drawn from Theorem 1.2. The source is a preprint; no published version is listed. Salmon proves it as his Theorem 5.4. In his notation the interlacing spectra are $x_\ell=q(a_\ell)$ and $y_j=q(b_j)$, his correlation $S_{\rm S}$ is $2\Gamma(a,b)$, and his cost $C_{\rm S}$, in natural logarithms, is $(\ln2)\,\Phi(a,b)$. The theorem bounds the exponential rate of the spherical Delsarte linear program by that cost whenever $s<S_{\rm S}$, and that program bounds $M(n,s)$ from above. His proof uses the constructions of OpenAI's Chapter 2; his paper is also a preprint.

Taking the infimum over all levels is the subject of the [closed hierarchy upper bound](closed-hierarchy-upper-bound.md), which this page does not state.

## Depends on

- [Asymptotic spherical code rate](../spherical-code-maximum-and-rate.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Eventual spherical code bound from a feasible interlacing, as a statement](eventual-code-bound-from-a-feasible-interlacing.md), which for a strictly feasible $(a,b)$ and any $B>\Phi(a,b)$ gives $M(n,s)<2^{Bn}$ in every sufficiently large dimension.
- The passage from codes to the rate: if $\log_2 M(n,s)/n<B$ for every $n\ge N$ then $R(s)\le B$, and taking the infimum over such $B$ and over the strictly feasible arrays at level $r$ gives $R(s)\le L_r(s)$.
- [Finiteness of the spherical code maximum](../spherical-code-maximum-lt-top.md) and [attainment of the maximum](../exists-card-eq-spherical-code-maximum.md), which make that logarithm a real number realized by a code, together with [positivity of the maximum](../spherical-code-maximum-pos.md), since $M(n,s)\ge1$ for $n\ge1$ keeps the logarithm away from the convention at zero.
- [Strict refinement of a weakly feasible spherical-code tuple, as a statement](strict-refinement-of-a-weakly-feasible-tuple.md), for the weak form $R(s)\le\kappa_r(s)$ the source states: a weakly feasible $(a,b)$ is replaced by arrays $(A,B)$, possibly at another level, with $s<2\Gamma(A,B)$ and $\Phi(A,B)<\Phi(a,b)$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): §1, the display after Theorem 1.2 and the paragraph following it, p. 31 (not read; unverified).
- A. Salmon, [*The Rate of the Delsarte Bound for Binary Codes and Spheres*](https://arxiv.org/abs/2610.21263), preprint (13 October 2026): §2, Definitions 2.1 and 2.3, and §5.1, (5.1), Lemma 5.3 and Theorem 5.4.
