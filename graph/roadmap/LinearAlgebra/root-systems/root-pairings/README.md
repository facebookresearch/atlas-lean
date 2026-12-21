# Root pairings

A root pairing over a commutative ring consists of a weight module and a coweight module in perfect bilinear duality; write $⟨x,y⟩$ for the pairing of a weight $x$ with a coweight $y$. It also has injectively indexed families of roots $a_i$ and coroots $b_i$ satisfying $⟨a_i,b_i⟩=2$. For each $i$ it specifies a permutation $s_i$ of the common indices, with $a_{s_i(j)}=a_j-⟨a_j,b_i⟩a_i$ and $b_{s_i(j)}=b_j-⟨a_i,b_j⟩b_i$.

## Idea

At a matching index the pairing is two, so reflecting the root in itself subtracts twice that root and leaves its negative. The coroot formula gives the corresponding sign change in the second module.

## Statements

- [Data and reflection laws of a root pairing](data-and-reflection-laws-of-a-root-pairing.md) (`RootPairing`)

## In Mathlib

- [`RootPairing.mk'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Basic.lean#L172 "RootPairing.mk'"): for finite injectively indexed root and coroot families in perfect duality over a characteristic-zero domain, with each matched pair evaluating to two, construct the index permutations when both families are stable under their respective reflections.
- [`RootPairing.ofBilinear`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/OfBilinear.lean#L117 "RootPairing.ofBilinear"): building a root pairing from reflective vectors of a bilinear form.
