# Explicit lower bound for the multicolor triangle Ramsey number, as a statement

This is the statement that for every integer $k\ge2$,

$$R_k(3)\ge \left(\frac{k^{1/3}}{6 e^{38}\log k}\right)^k,$$

where $R_k(3)$ is the multicolor triangle Ramsey number, $\log$ is natural, and the comparison is in $\mathbb R$. OpenAI's unrefereed Ten Advances (2026) claims that there is an absolute constant $c>0$ with $R_k(3)\ge(ck^{1/3}/\log k)^k$ for every integer $k\ge2$. The explicit constant $1/(6e^{38})$ comes from a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`) (not read; unverified), the first clause of its pinned statement.

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [All-color Ramsey lower bound from palette stages, as a statement](all-color-ramsey-lower-bound-at-palette-stages.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) (not read; unverified), an unrefereed preprint
- [Claimed statement: the first clause of the pinned statement](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/I_MulticolorTriangleRamsey.lean)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
