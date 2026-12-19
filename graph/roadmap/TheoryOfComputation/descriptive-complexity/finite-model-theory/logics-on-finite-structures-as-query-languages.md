# Logics on finite structures as query languages

The logics used in descriptive complexity are query languages on finite relational structures over a fixed finite vocabulary, which may or may not carry a linear order. Each sentence of such a logic defines the Boolean query of the finite structures that satisfy it. This page collects the three notions on which the descriptive-complexity pages rest, each stated on its own page:

- [first-order logic on finite relational structures](first-order-logic-on-finite-structures.md), with the Boolean query defined by a sentence;
- [first-order logic with least fixed points](first-order-logic-with-least-fixed-points.md), $\mathrm{FO}(\mathrm{LFP})$;
- [the standard binary encoding of finite structures](the-standard-binary-encoding-of-finite-structures.md), of length polynomial in the size of the universe, under which Boolean queries become languages and a logic has a data complexity.

## Depends on

- [First-order logic on finite relational structures](first-order-logic-on-finite-structures.md)
- [First-order logic with least fixed points on finite structures](first-order-logic-with-least-fixed-points.md)
- [The standard binary encoding of finite structures](the-standard-binary-encoding-of-finite-structures.md)

## Related topics

- The special cases on finite ordered graphs, [least fixed point definability on ordered graphs](../immerman-vardi-theorem/og-lfpdefinable.md) and [encodings of ordered graphs](../immerman-vardi-theorem/og-encodings.md), are on their own pages.
- Definability in existential second-order logic and in first-order logic with transitive closure, $\mathrm{FO}(\mathrm{TC})$, has pages of its own: [existential second-order definable graph classes](../fagin-s-theorem/fagin-esodefinable.md) and [transitive closure definability](../transitive-closure-logic-and-nl/tc-definable.md).

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author copy), <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>: Section 2.1 (structures, first-order logic and queries), Section 6.1 (the encoding of structures) and Sections 10.1 and 10.2 (least fixed points).
- N. Immerman, *Descriptive Complexity*, Springer, 1999.
