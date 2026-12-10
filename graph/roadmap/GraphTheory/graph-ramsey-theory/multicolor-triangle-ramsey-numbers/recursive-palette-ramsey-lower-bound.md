# Ramsey lower bound from a recursive palette construction, as a statement

This is the statement that the following holds. Let $H,a$ be natural numbers with $H\ge2$, $a\ge2$, and $\log H\le a$, where the logarithm is natural. Put $w=\lceil 2H\log H\rceil$, $s=w(w+1)+1$, and $q=Has$. Then the multicolor triangle Ramsey number satisfies

$$ R_q(3)\ge (H/e^4)^q. $$

The power and the comparison are in the reals, with natural exponent $q$. This bound applies at the specified color count, not automatically to all larger counts with the same exponent. It is claimed as an intermediate step of the proof of Theorem 1.1 in Chapter 9 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (Proposition 3.1, with the palette families of Lemma 2.3, pp. 233–235; version of 6 August 2026), with unspecified absolute constants. The constant $e^4$ and the parameter $a$ are those of `recursivePaletteRamsey_exponential_bound`, a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`). The source is a preprint; no published version is listed.

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Recursive separated-palette colorings, as a claimed construction](recursive-separated-palette-colorings.md)
- [Edge coloring for one palette stage](palette-stage-edge-coloring.md)
- [Triangle-freeness of a stage coloring](triangle-freeness-of-a-stage-coloring.md)
- [Order invariant for a palette stage](palette-stage-order-bound.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 9, "Super-exponential lower bounds for $R(3,\dots,3)$" (version of 6 August 2026; a preprint): Lemma 2.3, Proposition 3.1 and the proof of Theorem 1.1, pp. 233–235.
