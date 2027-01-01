# Simultaneous approximation above one prime detects field membership

Let $N/K$ be a finite extension of number fields, let $v$ be a finite place of $K$ and let $w$ range over **all** the places of $N$ above $v$. Write $\operatorname{ord}_w$ for the normalized additive valuation, with $\operatorname{ord}_w(0)=+\infty$. Suppose $u\in N$ satisfies $\operatorname{ord}_w(u)\ge 0$ for every such $w$.

Suppose there are strictly increasing positive integers $k_i$ and elements $y_i\in K$, indexed by $i\ge 1$, such that for every $i$ and every $w\mid v$,

$$
\operatorname{ord}_w(y_i)\ge 0,\qquad \operatorname{ord}_w(u-y_i)>k_i.
$$

Then $u\in K$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [Finite places as places](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/finite-place.md)

## Proof depends on

- [Primitive element theorem for finite separable field extensions](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md)
- [Étale algebras have nonzero discriminant](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/tale-algebras-and-the-trace-form/discr-ne-zero-of-etale.md)

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), Israel J. Math. 226 (2018), 579–633, [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3#page=33), §8, Proposition 8.3 and proof, pp. 33–34.
