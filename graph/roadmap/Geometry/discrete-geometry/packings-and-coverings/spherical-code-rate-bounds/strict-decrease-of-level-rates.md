# Strict decrease of the spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the level rates of the interlacing hierarchy decrease strictly,

$$L_{r+1}(s)<L_r(s),$$

where $L_r(s)$ is the infimum of $\Phi_r$ over the level-$r$ interlacing arrays with $s<2\Gamma_r$. The comparison includes the first step, from level zero. The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the first inequality of the first display of Corollary 1.3, proved there in Corollary 7.6. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Strict refinement of a weakly feasible spherical-code tuple](strict-refinement-of-a-weakly-feasible-tuple.md), the refinement that produces a strictly better tuple at the next level.
- The source's proof of the full strict hierarchy, its Corollary 7.6, which rests on the construction of §§4 to 7 and Appendix A, beginning with the representation graphs of its §4, and on the quantitative gain of one refinement step; this graph has no pages for either.

## Expansion

Break the proof down: state the refinement step that strictly improves a level-$r$ tuple at level $r+1$, the quantitative gain it produces, and the passage from one such step to the strict inequality between the level infima.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, Corollary 1.3, p. 31, and the remark before it that the full strict hierarchy is proved in Corollary 7.6.
