# Ramsey lower bound from a recursive palette construction, as a statement

This is the statement that the following holds. Let $H,a$ be natural numbers with $H\ge2$, $a\ge2$, and $\log H\le a$, where the logarithm is natural. Put $w=\lceil 2H\log H\rceil$, $s=w(w+1)+1$, and $q=Has$. Then the multicolor triangle Ramsey number satisfies

$$ R_q(3)\ge (H/e^4)^q. $$

The power and the comparison are in the reals, with natural exponent $q$. This bound applies at the specified color count, not automatically to all larger counts with the same exponent. OpenAI's unrefereed Ten Advances (2026) claims a bound of this form with unspecified absolute constants. The constant $e^4$ and the parameter $a$ are those of `recursivePaletteRamsey_exponential_bound`, a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`) (not read; unverified).

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Recursive separated-palette colorings, as a claimed construction](recursive-separated-palette-colorings.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (2026), an unrefereed preprint.
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*), which we have not read; we have not checked the statement against a source.
