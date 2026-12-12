# Monotonicity of the multicolor triangle Ramsey number

Let $R_k(3)$ be the least order of a complete graph at which every edge coloring from a palette of $k$ colors contains a monochromatic triangle; some of the colors may be unused. For all natural numbers $k\le \ell$,

$$
R_k(3)\le R_\ell(3).
$$

The statement includes the empty palette $k=0$ with the convention of the [Ramsey number definition](multicolor-triangle-ramsey-number.md).

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Finite Ramsey theorem for pairs](../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Sources

- OpenAI, `openai/ten-proofs` at `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, [`triangleRamseyNumber_mono`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L375-L383). The proof and equality of the source and ATLAS definitions were checked on 11 December 2026 with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; only `propext`, `Classical.choice`, and `Quot.sound` are used.
