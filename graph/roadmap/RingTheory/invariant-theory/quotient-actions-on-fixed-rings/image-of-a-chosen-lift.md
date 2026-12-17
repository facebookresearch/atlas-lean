# The image of a chosen lift of a translated coefficient

Let $B$ be a commutative semiring and $C$ a unital $B$-algebra, possibly noncommutative, with structure map $\iota:B\to C$. Let a group $G$ act on $C$ by semiring automorphisms. Suppose its normal subgroup $N$ acts faithfully on $C$, fixes the image of $B$ pointwise, and has no fixed elements in $C$ outside that image.

For $g\in G$ and $b\in B$, write $g\star b$ for the operation that chooses in $B$ a preimage of the translate of $\iota(b)$. It satisfies

$$\iota(g\star b)=g\cdot\iota(b).$$

Only the image of the choice is specified by this equation. No faithful action of $B$ on $C$ is assumed here, so this is not a uniqueness claim for the representative in $B$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsGaloisGroup.algebraMap_smulOfNormal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L177 "IsGaloisGroup.algebraMap_smulOfNormal").
