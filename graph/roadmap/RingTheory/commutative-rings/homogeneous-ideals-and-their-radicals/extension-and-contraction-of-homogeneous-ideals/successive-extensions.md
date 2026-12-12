# Two successive extensions equal extension along the composite

Let $A,B,C$ be unital semirings internally graded over a common additive monoid with decidable equality. Let $f:A\to B$ and $g:B\to C$ be degree-preserving unital homomorphisms. For any homogeneous left ideal $I$ of $A$, extension along $f$ and then along $g$ gives the same homogeneous left ideal of $C$ as extension along their composite:

$$g_!(f_!I)=(g\circ f)_!I.$$

In the first expression one takes the generated left ideal in $B$ before extending to $C$. In the second one generates a left ideal in $C$ directly from $g(f(I))$. The maps need not be onto.

## Related results

- [Extending a homogeneous left ideal](extension.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousIdeal.map_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Maps.lean#L83 "HomogeneousIdeal.map_map").
