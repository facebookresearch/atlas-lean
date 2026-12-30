# Transitive closure in ZF without Foundation

ZF without Foundation proves that every set $A$, including the empty set, has a unique least
transitive superset $T$, called its *transitive closure* $\mathrm{TC}(A)$. That is, $A \subseteq T$,
every $u \in T$ satisfies $u \subseteq T$, and $T \subseteq S$ for every transitive set $S$
with $A \subseteq S$.

## Depends on

- [Zermelo–Fraenkel set theory](zf-axioms.md) — the first-order theory with Foundation omitted.
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md) — closure under taking members.
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md) — derivability in the stated theory.

## Proof depends on

- [Infinity](../zermelo/infinity-sentence.md)
- [Separation](../zermelo/separation-sentence.md)
- [Pairing](../zermelo/pairing-sentence.md)
- [Ordered pairs](../ordered-pair.md)
- [Replacement in ZF](zf-axioms.md)
- [Union](../zermelo/union-sentence.md)
- [Extensionality](../zermelo/extensionality-sentence.md)

## Expansion

State existence and uniqueness of the finite iterates of union indexed by the natural numbers
of ZF without Foundation, with a single formula defining the iterates in that theory.

## Sources

- The theorem is derived here. The [axiom list](zf-axioms.md) and the
  [definition of transitivity](../transitive-sets-and-von-neumann-ordinals/transitive-set.md) supply only the conventions.
