# Deck transformation group

Let $E$ be a topological space, $X$ a set, and $p\colon E\to X$ a function. The deck transformation group $\operatorname{Deck}(p)$ is the subgroup of the homeomorphism group of $E$ consisting of the maps $h$ such that $p(h(e))=p(e)$ for every $e\in E$. Its multiplication is composition.

## Remarks

For a covering space $p\colon E\to X$, Hatcher calls an isomorphism of this covering space to itself a deck transformation. The group operation is composition (§1.3, p. 70).

## Sources

- Pinned definition of the group for a general map: [`deck`, lines 37–45](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Deck.lean#L37-L45).

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=79), the author's online edition, §1.3, p. 70, “Deck Transformations and Group Actions” (the definition for a covering map).
