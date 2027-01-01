# Existence and uniqueness of valuation on a transitive set

Work in ZF. For every transitive set $M$ and every set $G$ there is exactly one set function $v$ with domain $M$ satisfying

$$
v(x)=\{v(y):y\in M,\ \exists p\in G\ ((y,p)\in x)\}\qquad (x\in M).
$$

Its range is a transitive set in the ambient universe. If $M\subseteq M'$ are transitive sets, the function for $M'$ with the same $G$ restricts to the one for $M$. Neither $G\in M$ nor the filter axioms are required.

## Depends on

- [Zermelo–Fraenkel set theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)

## Proof depends on

- [Well-foundedness of the first-coordinate relation on names](first-coordinates-in-a-transitive-set.md)
- [Well-founded induction](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

## Expansion

Formalize the gluing of partial valuations on predecessor-closed domains. Use ambient Replacement to collect the unique values and their graph.

## Sources

Derived here in ZF. For the forcing convention, see Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §8, Definition 44, and §9, Definition 53.
