# All-color Ramsey lower bound between palette stages

For an integer $H\ge 2$, write $K(H)$ for the [terminal palette size](palette-stage-parameters.md):

$$
K(H)=H\max(2,\lceil\log H\rceil)(w(w+1)+1),\qquad w=\lceil2H\log H\rceil.
$$

For every integer $k\ge K(3)$ there exists an integer $H\ge 3$ such that $K(H)\le k<K(H+1)$ and

$$
R_k(3)\ge (H/e^{38})^k,
$$

where $R_k(3)$ is the [multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md), the logarithm is natural, and the comparison is in the reals. Colors need not all appear. This is a bound for every color count above the first eligible stage, not just for the sequence $K(H)$.

## Depends on

- [Palette stage parameters](palette-stage-parameters.md)
- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Bracketing a color count by palette stages](palette-stage-bracket.md)
- [Scaled color counts at adjacent palette stages](palette-adjacent-color-count.md)
- [Exponential lower-bound transfer between color counts](palette-exponential-transfer.md)
- [Ramsey lower bound from a recursive palette construction, as a statement](recursive-palette-ramsey-lower-bound.md)

## Proof sketch

Bracket $k$ by adjacent stages. The hypothesis $k\ge K(3)$ rules out the bracket at $H=2$. Set $k_0=K(H)$ and $a=\max(2,\lceil\log H\rceil)$. Since $k<K(H+1)$, the scaled adjacent-stage comparison implies $ak\le(a+34)k_0$. The exponential transfer compares $(H/e^{38})^k$ to $(H/e^4)^{k_0}$, which is bounded by $R_{k_0}(3)$ by the recursive palette construction. A coloring using $k_0$ labels is also a coloring using $k\ge k_0$ available labels, so $R_{k_0}(3)\le R_k(3)$.

## Sources

- OpenAI, [the checked Lean proof `allColourPaletteRamsey_exponential_bound_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2556-L2592).
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (2026), Chapter 9, an unrefereed preprint; its stage bound uses unspecified absolute constants.
