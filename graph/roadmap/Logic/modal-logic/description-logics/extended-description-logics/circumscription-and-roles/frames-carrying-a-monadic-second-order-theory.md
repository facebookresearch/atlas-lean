# Frames of several roles that carry the monadic second-order theory of a binary relation

There are a finite set $R$ of role names, a concept $\Gamma\in\mathrm{ALC}^R$ and a computable map $T$ from the sentences of [$\mathrm{MSO}(r)$](../../../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-logic-one-binary-relation.md) to $\mathrm{ALC}^R$ concepts without concept names with the following properties. As $T(\varphi)$ has no concept names, its extension $T(\varphi)^{\mathcal G}$ depends only on the $R$-frame $\mathcal G$.

1. If $\mathcal G$ is an $R$-frame with [$\mathcal G\models\Gamma$](alc-frame-consequence.md) and $x\in\Delta^{\mathcal G}$, then there is an $\mathrm{MSO}(r)$ structure $\mathfrak A$ such that, for every sentence $\varphi$, $x\in T(\varphi)^{\mathcal G}$ if and only if $\mathfrak A\models\varphi$.
2. For every $\mathrm{MSO}(r)$ structure $\mathfrak A$ there is an $R$-frame $\mathcal G$ with $\mathcal G\models\Gamma$ such that, for every sentence $\varphi$ and every $x\in\Delta^{\mathcal G}$, $x\in T(\varphi)^{\mathcal G}$ if and only if $\mathfrak A\models\varphi$.

## Depends on

- [Monadic second-order logic with one binary relation](../../../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-logic-one-binary-relation.md)
- [Frame consequence for ALC concepts](alc-frame-consequence.md)

## Proof depends on

- [Frame correspondence for Löb's axiom](../../../provability-logic-gl/frame-valid-axiom-lob-iff.md)
- [Well-ordering theorem](../../../../../SetTheory/cardinal-arithmetic/well-ordering-theorem.md)
- [Multiplying two infinite sizes](../../../../../SetTheory/cardinal-arithmetic/products-of-infinite-cardinals/multiplying-two-infinite-sizes.md)

## Expansion

Compare the frames with those of Thomason's proof, to which the cited article refers. The concept $\Gamma$ says that two roles form a well-order, which makes single points expressible, that every pair of points is coded by a point, and that every set of elements is coded by a point; $T$ evaluates a formula on points that code assignments.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in Description Logic*, *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, Theorem 20, p. 746, attributed there to Thomason (not read; unverified), for the theorem that these frames serve.
- The concept $\Gamma$, the map $T$ and both assertions are derived here.
