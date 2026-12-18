# Embedding the base group in an HNN extension

Let $G$ be a group, $A,B$ subgroups and $\varphi:A\to B$ an isomorphism. Adjoin a generator $t$ to $G$ with the relations $tat^{-1}=\varphi(a)$ for all $a\in A$, obtaining the HNN extension $E$. The canonical homomorphism $G\to E$ is injective; neither subgroup is required to be proper or nontrivial.

## Idea

The new generator prescribes a conjugation between the two subgroups without collapsing elements of the original group.

## Statements

- [Injectivity of the original group map](base-injection.md) — `HNNExtension.of_injective`.
- [Maps out of an HNN extension agree on generators](homomorphism-equality.md)
