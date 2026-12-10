# All-color Ramsey lower bound from palette stages, as a statement

This is the statement that for every integer $k\ge K(3)$ there is an integer $H\ge3$ such that $K(H)\le k<K(H+1)$ and $R_k(3)\ge(H/e^{38})^k$ in the reals. Here

$$K(H)=H\max(2,\lceil\log H\rceil)(w(w+1)+1),\qquad w=\lceil2H\log H\rceil.$$

This is a bound for all color counts above the first eligible stage, not just for the sequence $K(H)$. It is claimed as an intermediate step of the proof of Theorem 1.1 in Chapter 9 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (p. 234; version of 6 August 2026), which states it for the color counts $k_H=Hs(H)\lceil\log H\rceil$, with $s(H)=m(m+1)+1$ and $m=\lceil2H\log H\rceil$, and with unspecified absolute constants. The constant $e^{-38}$ and the stage counts $K(H)$ are those of `allColourPaletteRamsey_exponential_bound_sharp`, a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`). The source is a preprint; no published version is listed.

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Ramsey lower bound from a recursive palette construction, as a statement](recursive-palette-ramsey-lower-bound.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 9, "Super-exponential lower bounds for $R(3,\dots,3)$" (version of 6 August 2026; a preprint): the proof of Theorem 1.1, p. 234.
