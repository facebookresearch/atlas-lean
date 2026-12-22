# Irreducibility by invariant subspaces

Mathlib calls a root pairing irreducible if its weight and coweight spaces are both nonzero and neither has a nonzero proper subspace invariant under all its reflections (root reflections on weights, coroot reflections on coweights). The root index set need not be nonempty. Over a field, if the weight space is nonzero, it suffices to test the weight side: the pairing is irreducible exactly when its only subspaces of weights invariant under every root reflection are zero and the whole weight space.

## Idea

One tests the whole reflection action at once: a subspace preserved by a single reflection need not be preserved by the others.

## Statements

- [The invariant subspace criterion](the-invariant-subspace-criterion.md) (`RootPairing.isIrreducible_iff_invtRootSubmodule`)
