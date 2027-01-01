# Uniform substitution from Cmin to bC

Let $\sigma$ send each propositional variable to an arbitrary bC formula, possibly containing the consistency connective. Extend it to Cmin formulas by commuting with $\wedge,\vee,\to,\neg$. The replacement is simultaneous: variables inside an inserted formula are not replaced again.

For any set $\Delta$ of Cmin formulas, put $\sigma[\Delta]=\{\sigma(A):A\in\Delta\}$. For every Cmin formula $C$,

$$
\Delta\vdash_{\mathrm{C_{min}}} C
\quad\Longrightarrow\quad
\sigma[\Delta]\vdash_{\mathrm{bC}}\sigma(C).
$$

No injectivity or disjointness of the substituted formulas is required.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [The basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md)

## Expansion

Check the shared schemas (Min1) through (Min11) and the premise convention in the two calculus definitions.

## Sources

The result is derived here from the definitions of [Cmin](the-hilbert-calculus-cmin.md) and [bC](the-basic-logic-of-inconsistency-bc.md).
