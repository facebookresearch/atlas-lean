# Formal smoothness of field extensions in characteristic zero

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md) of characteristic zero.
Every extension field $K$ of $k$ is formally smooth over $k$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Transcendence bases exist and any two have the same cardinality](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-bases-exist-and-have-the-same-cardinality.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md), for the algebraic extension $K/k(S)$ below
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md)
- [Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)
- [A transcendence basis with separable algebraic remainder](../../../../FieldTheory/transcendental-extensions/separably-generated-extensions/a-transcendence-basis-with-separable-algebraic-r.md)
- [A separating transcendence family and a lifting property](../../../algebras-and-differentials/smooth-and-formally-smooth-algebras/formal-smoothness-of-separably-generated-fields/a-separating-transcendence-family-and-a-lifting.md)

## Expansion

- Define formally smooth ring maps (Stacks, Tag 00TI).
- Choose a transcendence basis $S$ of $K/k$, and prove that the algebraic extension $K/k(S)$ is [separable](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md), because $k(S)$ has characteristic zero. Hence $K/k$ is [separably generated](../../../../FieldTheory/transcendental-extensions/separably-generated-extensions/README.md). The extension $K/k$ itself is not algebraic unless $S$ is empty: $t$ is transcendental over $\mathbf Q$ in $\mathbf Q(t)$.
- Apply the same argument to every subextension of $K/k$ that is finitely generated over $k$: this says that $K/k$ is separable in the wider sense of Stacks, Tag 030O, which does not ask the extension to be algebraic (Stacks, Tags 030Y and 030Z).
- Apply the [formal smoothness of separably generated extensions](../../../algebras-and-differentials/smooth-and-formally-smooth-algebras/formal-smoothness-of-separably-generated-fields/README.md) to $K/k$ and $S$. For extensions that are separable in the wider sense, formal smoothness is Stacks, Tag 0320, part (3).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.158 (Formally smooth field extensions),
  Tag 0321, part (1), with its proof, <https://stacks.math.columbia.edu/tag/0321>;
  Tag 0320, part (3), <https://stacks.math.columbia.edu/tag/0320>.
- The Stacks Project, version a04446e (28 July 2026), separable field extensions, Tag 030O,
  <https://stacks.math.columbia.edu/tag/030O>; perfect fields, Tags 030Y and 030Z,
  <https://stacks.math.columbia.edu/tag/030Y>, <https://stacks.math.columbia.edu/tag/030Z>.
- The Stacks Project, version a04446e (28 July 2026), definition of formally smooth ring maps,
  Tag 00TI, <https://stacks.math.columbia.edu/tag/00TI>.
