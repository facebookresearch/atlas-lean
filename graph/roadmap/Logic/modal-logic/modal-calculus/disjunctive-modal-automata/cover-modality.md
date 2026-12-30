# The cover modality in terms of diamonds and a box

Let $a$ be an action and $A$ a finite set of [multimodal μ-calculus formulas](multimodal-mu-formulas.md). Take the cover $a\to A$ to be [well named](well-named-mu-calculus-binding.md) and [guarded](guarded-mu-calculus-formula.md), as in the convention following Proposition 2.4 of the source. For every [transition system](multimodal-mu-satisfaction.md) $M$ with nonempty state set, every state $s$ of $M$ and every variable assignment $v$,

$$
M,s,v\models (a\to A)
\quad\Longleftrightarrow\quad
M,s,v\models \Bigg(
\left(\bigwedge_{\alpha\in A}\langle a\rangle\alpha\right)
\wedge [a]\left(\bigvee_{\alpha\in A}\alpha\right)\Bigg).
$$

The empty conjunction is $\top$ and the empty disjunction is $\bot$. The equivalence compares truth at a state, not syntactic identity.

## Depends on

- [Multimodal μ-calculus formulas with the cover constructor](multimodal-mu-formulas.md)
- [Satisfaction in the multimodal μ-calculus](multimodal-mu-satisfaction.md)
- [Well-named formulas and their binding function](well-named-mu-calculus-binding.md)
- [Guardedness in the modal μ-calculus](guarded-mu-calculus-formula.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, [*Automata for the modal μ-calculus and related results*](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf), BRICS RS-95-27 (May 1995), §2, pp. 3–5, semantics, convention after Proposition 2.4, Definition 2.5 and Remark 2.6. The report's final publication list records its acceptance for MFCS 1995 (entry RS-95-27, read 2026-12-19).
