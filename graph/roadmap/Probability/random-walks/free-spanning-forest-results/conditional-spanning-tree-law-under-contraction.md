# Conditional weighted spanning-tree law under contraction

Let $G$ be a finite connected network with positive conductances and let $F$ be an acyclic subset of its edges. Give $T_G$ the [weighted spanning-tree law](weighted-spanning-tree-law.md). In $G/F$, identify vertices joined by paths in $F$, and keep the original identities and conductances of the other edges. The quotient may have loops or parallel edges; a loop belongs to no tree. Give $T_{G/F}$ the weighted spanning-tree law of the quotient. Then

$$
\operatorname{Law}(T_G\mid F\subseteq T_G)=\operatorname{Law}(F\cup T_{G/F}),
$$

where both sides are laws of sets of original edge identities. The conditioning event has positive probability for acyclic $F$. If the contraction has one vertex, its spanning tree is empty.

## Depends on

- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)

## Proof depends on

None listed.

## Expansion

Isolate the bijection between spanning trees containing the given acyclic edge set and spanning trees of the edge-labelled contraction.

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [§4, Proposition 4.2, p. 10](https://doi.org/10.1214/aop/1008956321), including the preceding paragraph defining the contracted network and preserving edge identities.
