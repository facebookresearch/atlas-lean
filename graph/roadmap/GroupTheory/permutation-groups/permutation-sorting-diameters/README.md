# Permutation sorting diameters

Combinatorial sorting diameters of classical permutation Cayley graphs: prefix reversals (pancake problem, Gates–Papadimitriou $(5n+5)/3$, Heydari–Sudborough $15n/14$, Chitturi et al. $(18/11)n + O(1)$), signed prefix reversals (burnt pancake problem, Cohen–Blum $3n/2$ and $2n - 2$ bounds), LRX cycle-plus-transposition generators, and Rubik's cube puzzle subgroup structure and diameters (God's number $20$ in the half-turn metric and $\Theta(n^2 / \log n)$ for the $n \times n \times n$ cube).

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)
- [Gates–Papadimitriou upper bound for the pancake diameter](gates-papadimitriou-pancake-upper-bound.md)
- [Heydari–Sudborough lower bound for the pancake diameter](heydari-sudborough-pancake-lower-bound.md)
- [Chitturi et al. $(18/11)n$ upper bound for the pancake diameter](chitturi-pancake-upper-bound.md)
- [Burnt pancake Cayley graph on the hyperoctahedral group](burnt-pancake-cayley-graph.md)
- [Cohen–Blum upper bound for the burnt pancake diameter](cohen-blum-burnt-pancake-upper-bound.md)
- [Lower bound for the burnt pancake diameter](burnt-pancake-lower-bound.md)
- [LRX cycle-plus-transposition Cayley graph of the symmetric group](lrx-cycle-transposition-cayley-graph.md)
- [Quadratic diameter upper bound for the LRX generating set of $S_n$](lrx-cayley-diameter-quadratic-bounds.md)
- [Rubik's cube group](rubiks-cube-group.md)
- [Structure and exact order of the $3 \times 3 \times 3$ Rubik's cube group](rubiks-cube-group-structure-and-order.md)
- [Diameter of the $3 \times 3 \times 3$ Rubik's cube group in the half-turn metric](rubiks-cube-half-turn-diameter.md)
- [Asymptotic $\Theta(n^2 / \log n)$ diameter of the $n \times n \times n$ Rubik's cube](generalized-rubiks-cube-diameter.md)
- [Quarter-turn model of the generalized Rubik’s cube](rubiks-cube-quarter-turn-model.md)
- [Localized three-cycles on a Rubik’s cube cluster](rubiks-cube-local-three-cycles.md)
- [Even permutations can be realized within one interior cube cluster](rubiks-cube-local-even-permutations.md)
- [Exponential count of reachable Rubik’s cube colorings](rubiks-cube-reachable-color-count.md)

## Related topics

- [Symmetric group Cayley metrics](../symmetric-group-cayley-capstone/README.md): adjacent-transposition and all-transposition diameters on $S_n$.
- [Sorting by prefix transpositions](../../../Biology/bioinformatics/genome-rearrangements/transposition-distances/sorting-by-prefix-transpositions/README.md): prefix-transposition diameter bounds.
- [Sorting by prefix reversals (NP-completeness)](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/sorting-by-prefix-reversals/README.md): computational hardness of minimum pancake sorting.

## In Mathlib

- [An n-cycle and an adjacent transposition generate the symmetric group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Closure.lean#L45 "Equiv.Perm.closure_cycle_adjacent_swap")
