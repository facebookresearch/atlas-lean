# Standard étale presentations

Let $S$ be a commutative unital algebra over a commutative ring $R$ with identity. A **standard étale presentation** of $S$ over $R$ specifies a standard étale pair $(f,g)$ and an element $x\in S$. It requires $f(x)=0$, requires $g(x)$ to be a unit, and requires the evaluation map

$$
R[X][Y]/(f(X),Yg(X)-1)\longrightarrow S,\qquad X\longmapsto x,\quad Y\longmapsto g(x)^{-1},
$$

to be bijective. Thus the element $x$ is part of the presentation, not just an element whose existence is asserted.

## Idea

A monic root equation alone does not give an étale presentation. Invert the second polynomial at the root and require the derivative of the first polynomial to be a unit there.

## Statements

- [A chosen standard étale presentation of an algebra](a-chosen-standard-etale-presentation.md)
- [Polynomial data for a standard étale presentation](standard-etale-pair.md) — specifies the polynomial data and the derivative condition.
- [The algebra presented by a standard étale pair](standard-etale-pair-algebra.md) — constructs the algebra that the chosen presentation identifies.
- [Localizing the monic root algebra gives the standard étale presentation](localizing-the-adjoined-root.md) — realizes the presentation by adjoining a root and inverting an element.
- [Maps out of a standard étale presentation](maps-from-a-standard-etale-pair.md) — characterizes maps out of the presented algebra.
- [The derivative is a unit at an admissible root](derivative-at-an-admissible-root.md) — gives the unit needed for root correction.
- [Unique correction of a standard étale root across a square-zero ideal](square-zero-root-correction.md) — supplies the lifting property for an admissible root.
- [Changing scalars in a chosen standard étale presentation](base-change-of-a-standard-etale-presentation.md) — transports the presentation to another base.
- [Principal localization preserves standard étaleness over the original base](principal-localization-of-a-standard-etale-algebra.md) — describes stability under localizing the presented algebra.
