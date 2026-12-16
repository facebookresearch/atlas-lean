# The quotient acts on a faithfully represented coefficient semiring

Let $B$ be a commutative semiring and $C$ a unital $B$-algebra, possibly noncommutative, with structure map $\iota:B\to C$. Let a group $G$ act on $C$ by semiring automorphisms. Suppose its normal subgroup $N$ acts faithfully on $C$, fixes the image of $B$ pointwise, and has no fixed elements in $C$ outside that image.

Assume in addition that $B$ acts faithfully by scalars on $C$: two scalars acting identically on all of $C$ must be equal. There is an action of $G/N$ on $B$ by semiring automorphisms. For $g\in G$ and $b\in B$ its value $(gN)\cdot b$ is the unique element of $B$ satisfying

$$\iota\big((gN)\cdot b\big)=g\cdot\iota(b).$$

The additional faithfulness is for the coefficient action, not a requirement that the quotient group act faithfully on $B$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsGaloisGroup.mulSemiringActionQuotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L204 "IsGaloisGroup.mulSemiringActionQuotient").
