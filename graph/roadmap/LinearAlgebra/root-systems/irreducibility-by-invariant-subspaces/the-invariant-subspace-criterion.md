# The invariant subspace criterion

Mathlib calls a root pairing irreducible if its weight and coweight spaces are both nonzero and neither has a nonzero proper subspace invariant under all its reflections (root reflections on weights, coroot reflections on coweights). The root index set need not be nonempty. Over a field, if the weight space is nonzero, it suffices to test the weight side: the pairing is irreducible exactly when its only subspaces of weights invariant under every root reflection are zero and the whole weight space.

Source: Mathlib, [`RootPairing.isIrreducible_iff_invtRootSubmodule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Irreducible.lean#L232 "RootPairing.isIrreducible_iff_invtRootSubmodule").
