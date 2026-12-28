# Sheaves of abelian groups and stalkwise exactness

Let $\mathcal C$ be an abelian concrete category with all limits and colimits whose forgetful functor preserves limits and filtered colimits, and let $X$ be a topological space. A short complex $A\to B\to C$ of $\mathcal C$-valued sheaves on $X$ is exact if and only if, for every point $x$ of $X$, the induced short complex of stalks $A_x\to B_x\to C_x$ is exact in $\mathcal C$.

## Idea

Exactness of sheaves is a local property: it can fail on sections over an open set while holding at every stalk, and it is the stalk test that matches exactness in the abelian category of sheaves. Abelian groups are the basic example of such a category $\mathcal C$.

## Statements

- [Exactness of a complex of sheaves can be read off on stalks (`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`)](exactness-of-a-complex-of-sheaves-can-be-read-of.md)
- [A sheaf is zero exactly when all its stalks are zero (`TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero`)](a-sheaf-is-zero-exactly-when-all-its-stalks-are.md): Serves the main statement: the exactness test reduces to this test applied to homology.

## In Mathlib

- [For a short complex of sheaves of abelian groups that is exact in the middle and has a monic first map, a section of the middle sheaf that maps to zero lifts to a section of the first sheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/AddCommGrpCat.lean#L39 "TopCat.Sheaf.sections_exact_of_left_exact")
