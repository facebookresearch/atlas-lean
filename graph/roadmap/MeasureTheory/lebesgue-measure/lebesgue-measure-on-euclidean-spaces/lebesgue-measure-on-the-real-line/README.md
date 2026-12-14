# Lebesgue measure on the real line

The Lebesgue outer measure of $A \subseteq \mathbb{R}$ is $m^*(A) = \inf \sum_k \ell(I_k)$ over the sequences of open
intervals $I_k$ that cover $A$, where $\ell(I)$ is the length of the interval $I$. A set $A$ is Lebesgue measurable if it contains a Borel set $B$ with
$m^*(A \setminus B) = 0$, and Lebesgue measure assigns to each such set the number $m(A) = m^*(A)$.

## Idea

Outer measure is defined for every subset of $\mathbb{R}$ and gives each interval its length, but it is not additive on
all sets, as the Vitali set shows. The Lebesgue measurable sets form a σ-algebra containing the Borel sets, on which
$m$ is countably additive, so $m$ is a measure; it is the completion of its restriction to the Borel sets. A Lebesgue
measurable set differs from a Borel set by a set of outer measure $0$; other approaches define the same sets through
Carathéodory's criterion or approximation from outside by open sets.

## Statements

- [Lebesgue measure on the real line](lebesgue-measure.md)
- [Lebesgue measure of a half-open interval](lebesgue-measure-of-a-half-open-interval.md): its value on intervals of the form $(a, b]$
- [Countable sets for measures vanishing on singletons](countable-null.md): why countable sets have zero length.
- [Lebesgue measure of a closed interval](closed-interval.md): includes both endpoints and the singleton case.
- [Lebesgue measure of an open interval](open-interval.md): computes length with both endpoints excluded.
- [Lebesgue measure with the left endpoint included](left-closed-interval.md): complements the right-closed interval formula.
- [Uncountability of intervals containing distinct points](uncountable-interval.md): uses positive interval length to rule out countability.

## Background

- [σ-algebras](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/README.md): Borel sets
- [Measures](../../../measures/measures-and-countable-additivity/measures/README.md): measures

## Sources

- Mathlib: [Lebesgue measure of a closed interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L87-L88) and [measure of a left-open, right-closed interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L111-L112).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
