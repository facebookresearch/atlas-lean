# Disjunctive formulas of the multimodal μ-calculus

Work with [well-named](well-named-mu-calculus-binding.md), [guarded](guarded-mu-calculus-formula.md) [formulas in the extended grammar](multimodal-mu-formulas.md). The **disjunctive formulas** form the least class $D$ in this syntax closed under the following rules. Each rule requires its result to remain well named and guarded.

1. Each variable $X$ belongs to $D$.
2. If $\alpha,\beta\in D$, then $\alpha\vee\beta\in D$.
3. For $\alpha\in D$, both $\mu X.\alpha$ and $\nu X.\alpha$ belong to $D$ if $X$ occurs only positively in $\alpha$ and never in a context $X\wedge\gamma$ for any formula $\gamma$.
4. A finite conjunction belongs to $D$ if each conjunct is either a literal or a cover $a\to A$ with $A$ a finite subset of $D$, and no two cover conjuncts use the same action $a$. The literals are variables, propositional letters (including $\top$ and $\bot$) and negated propositional letters. A single conjunct stands for itself and the empty conjunction for $\top$.

The fourth rule tests covers as constructors, not as their [expansions into ordinary modalities](cover-modality.md).

## Depends on

- [Multimodal μ-calculus formulas with the cover constructor](multimodal-mu-formulas.md)
- [Well-named formulas and their binding function](well-named-mu-calculus-binding.md)
- [Guardedness in the modal μ-calculus](guarded-mu-calculus-formula.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, [*Automata for the modal μ-calculus and related results*](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf), BRICS RS-95-27 (May 1995), §2, pp. 3–5 (literals, convention after Proposition 2.4, Definition 2.5 and Remark 2.6), and §4, p. 7, Definition 4.1 and Remark 4.2. The report's final publication list records its acceptance for MFCS 1995 (entry RS-95-27, read 2026-12-19).
