# Spherical code rate bounded by the interlacing hierarchy, as a statement

This is the statement that, for every $0<s<1$ and every level $r$, the [asymptotic spherical code rate](spherical-code-maximum-and-rate.md) satisfies $R(s)\le L_r(s)$, and hence $R(s)\le\inf_{r\ge0}L_r(s)$, where $L_r(s)$ is the infimum of $\Phi$ over the level-$r$ interlacing arrays with $s\le2\Gamma$. The source writes $R_{\rm sph}$ for the rate $R$, and $\kappa_r$ for the level rate of the [interlaced objectives](interlaced-spherical-code-objectives.md) page with the infimum taken under the non-strict constraint $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5), and then $\overline\kappa_r=\mathcal T L_r=L_r^{\rm loc}$. Its arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the consequence drawn from Theorem 1.2, with the non-strict spectral constraint obtained by approximating its equality boundary. The source is a preprint; no published version is listed.

## Depends on

- [Asymptotic spherical code rate](spherical-code-maximum-and-rate.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Eventual spherical code bound from a feasible interlacing, as a statement](eventual-code-bound-from-a-feasible-interlacing.md), which bounds the cardinality in every sufficiently large dimension and so bounds the limit superior defining the rate.
- [Strict refinement of a weakly feasible spherical-code tuple, as a statement](strict-refinement-of-a-weakly-feasible-tuple.md), which carries the bound from the strict constraint $s<2\Gamma$ to the non-strict one.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, the display after Theorem 1.2 and the paragraph following it, p. 31.
