# Strict decrease of the spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the level rates of the interlacing hierarchy decrease strictly,

$$L_{r+1}(s)<L_r(s),$$

where $L_r(s)$ is the infimum of $\Phi_r$ over the level-$r$ interlacing arrays with $s<2\Gamma_r$. The comparison includes the first step, from level zero. The source writes $\kappa_r$ for this level rate and takes its infimum under the non-strict constraint $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the first inequality of the first display of Corollary 1.3, proved there in Corollary 7.6. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Strict refinement of a weakly feasible spherical-code tuple](strict-refinement-of-a-weakly-feasible-tuple.md), which turns a weakly feasible tuple into a strictly feasible one with a smaller objective, at a level that may change.
- The source's proof of the full strict hierarchy, its Corollary 7.6, which rests on the construction of §§4 to 7 and Appendix A, beginning with the representation graphs of its §4; on its Proposition 7.3, whose first part opens a zero terminal coordinate at the same level and whose second part raises a tuple with positive terminal coordinate to the next level, each strictly increasing $2\Gamma$ and decreasing $\Phi$; and on its Lemma 7.5, the compactified limit datum of a sequence of strictly interlacing level-$r$ tuples with bounded exponents. This graph has pages for none of them.

## Expansion

Break the proof down: state the two parts of Proposition 7.3, the opening of a zero terminal coordinate and the passage to the next level, the compactified limit datum of Lemma 7.5, and the passage from them to the strict inequality between the level infima, over §§4 to 7 and Appendix A of the source.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, Corollary 1.3, p. 31, and the remark before it that the full strict hierarchy is proved in Corollary 7.6.
