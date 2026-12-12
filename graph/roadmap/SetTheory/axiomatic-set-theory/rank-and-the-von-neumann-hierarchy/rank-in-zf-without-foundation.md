# Rank of a set in ZF without Foundation

Work in ZF without Foundation, with the stages $V_\alpha$ of the cumulative hierarchy and the class
$V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$. For a set $x$ included in some stage, the **rank**
$\operatorname{rank}(x)$ is the least ordinal $\alpha$ such that $x \subseteq V_\alpha$. Every member of
$V$ is included in some stage, so every member of $V$ has a rank, and so does every subset of a stage.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)

## Remarks

- Mathlib defines a rank on its model `ZFSet` of ZF as `ZFSet.rank`, with the stages `ZFSet.vonNeumann`. `ZFSet` is a model in which Foundation holds, so its rank is not this object-theory definition in ZF without Foundation, and it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Definition 11.15 ($\operatorname{rank}(A)$ is the least $\alpha$ with $A \subseteq V_\alpha$), p. 159, available in ZF⁻, ZF without Foundation, for sets included in some stage (p. 160). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
