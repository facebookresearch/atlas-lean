# In ZF without Foundation, membership lowers rank

Work in ZF without Foundation, with the stages $V_\alpha$ of the cumulative hierarchy and the
[rank](rank-in-zf-without-foundation.md) of a set included in some stage. ZF without Foundation proves:

1. for every ordinal $\alpha$ and every set $x$, $x \in V_\alpha$ if and only if $x$ is included in some stage and $\operatorname{rank}(x) \in \alpha$;
2. if $A$ is included in some stage and $B \in A$, then $B$ is included in some stage and $\operatorname{rank}(B) \in \operatorname{rank}(A)$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)
- [Rank of a set in ZF without Foundation](rank-in-zf-without-foundation.md)

## Proof depends on

- [In ZF without Foundation, the stages of the cumulative hierarchy are transitive and cumulative](stages-of-the-cumulative-hierarchy-are-transitive-and-cumulative.md)

## Remarks

- For Mathlib's model `ZFSet` of ZF, `ZFSet.mem_vonNeumann` and `ZFSet.rank_lt_of_mem` state the corresponding facts. `ZFSet` is a model in which Foundation holds, so its rank is not this object-theory prerequisite in ZF without Foundation, and these are not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Proposition 11.17 ($V_\alpha$ is the set of the $x$ with $\operatorname{rank}(x) \in \alpha$) and Proposition 11.18 ($B \in A$ gives $\operatorname{rank}(B) \in \operatorname{rank}(A)$), p. 159, which the text notes are available in ZF⁻ with Regularity (p. 160). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
