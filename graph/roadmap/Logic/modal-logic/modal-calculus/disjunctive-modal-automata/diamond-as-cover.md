# Expressing a diamond by a cover

Let $a$ be an action and $\alpha$ a [well-named](well-named-mu-calculus-binding.md), [guarded](guarded-mu-calculus-formula.md) [multimodal μ-calculus formula](multimodal-mu-formulas.md). In every [transition system](multimodal-mu-satisfaction.md) $M$ with nonempty state set, at every state $s$ and under every variable assignment $v$,

$$
M,s,v\models\langle a\rangle\alpha
\quad\Longleftrightarrow\quad
M,s,v\models (a\to\{\alpha,\top\}).
$$

Here $a\to A$ is the cover with argument set $A$, and $\top$ is the constant true at every state.

## Depends on

- [Multimodal μ-calculus formulas with the cover constructor](multimodal-mu-formulas.md)
- [Satisfaction in the multimodal μ-calculus](multimodal-mu-satisfaction.md)
- [Well-named formulas and their binding function](well-named-mu-calculus-binding.md)
- [Guardedness in the modal μ-calculus](guarded-mu-calculus-formula.md)

## Proof depends on

- [The cover modality in terms of diamonds and a box](cover-modality.md)

## Sources

- D. Janin and I. Walukiewicz, [*Automata for the modal μ-calculus and related results*](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf), BRICS RS-95-27 (May 1995), §2, pp. 3–5, semantics, convention after Proposition 2.4, Definition 2.5 and Remark 2.6 (diamond). The report's final publication list records its acceptance for MFCS 1995 (entry RS-95-27, read 2026-12-19).
