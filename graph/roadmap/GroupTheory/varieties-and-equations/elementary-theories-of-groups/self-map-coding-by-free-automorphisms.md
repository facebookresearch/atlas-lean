# Automorphisms encode all self-maps of half a free basis

Let $F$ be a group with an infinite free basis $B$, so that every map from $B$ into any group extends uniquely to a homomorphism from $F$. Use the two-sorted first-order structure with sorts $F$ and $\operatorname{Aut}(F)$, their group operations, the evaluation action $(\sigma,z)\mapsto\sigma(z)$, and a unary predicate for $B$ on $F$. Here $\operatorname{Aut}(F)$ is the group of bijective homomorphisms $F\to F$ under composition. Partition $B=B_1\sqcup B_2$ into parts of equal cardinality. Choose automorphisms $\pi_0,\pi_1$ such that the basis elements fixed by $\pi_0$ are exactly $B_1$ and $\pi_1(B_1)=B_2$. Let $\Sigma$ consist of the automorphisms $\sigma$ that fix every $b\in B_1$ and satisfy $\forall b\in B_1\;\exists c\in B_1\;\sigma(\pi_1(b))=\pi_1(b)c$. With parameters $\pi_0,\pi_1$, the definable domains $B_1$ and $\Sigma$ and the relation $E(\sigma,b,c)$ given by that equality form a copy of the two-sorted structure of $B_1$ and all functions $B_1\to B_1$, with $E$ as the graph of evaluation.

## Depends on

- [Group](../../group-basics/group.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)

## Proof depends on

None.

## Sources

- V. Tolstykh, "Set theory is interpretable in the automorphism group of an infinitely generated free group", Journal of the London Mathematical Society 62 (2000), 16–26, doi:10.1112/S0024610700008760; arXiv:math/9712249v1, proof of Theorem 7.1, forward function-coding construction, pp. 22–23.
