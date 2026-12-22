# The quotient action agrees with a compatible action on the coefficients

Let $B$ be a commutative semiring and $C$ a unital $B$-algebra, possibly noncommutative, with structure map $\iota:B\to C$. Let a group $G$ act on $C$ by semiring automorphisms. Suppose its normal subgroup $N$ acts faithfully on $C$, fixes the image of $B$ pointwise, and has no fixed elements in $C$ outside that image.

Assume the scalar action of $B$ on $C$ is faithful. Suppose $G$ already acts by semiring automorphisms on $B$ compatibly with the scalar action on $C$: for $g\in G$, $b\in B$, $c\in C$, one has $g\cdot(bc)=(g\cdot b)(g\cdot c)$, where $bc$ denotes scalar multiplication through $\iota$. Then for the induced $G/N$-action on $B$ and every $g\in G$, $b\in B$,

$$(gN)\cdot b=g\cdot b.$$

The right side uses the given action on $B$; the left side uses the action constructed from the action on $C$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsGaloisGroup.mulSemiringActionQuotient_smul_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L219 "IsGaloisGroup.mulSemiringActionQuotient_smul_def").
