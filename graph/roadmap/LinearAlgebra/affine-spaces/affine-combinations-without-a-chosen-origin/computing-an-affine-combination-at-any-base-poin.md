# Computing an affine combination at any base point

Let points $p_i$ in an affine space over a ring have weights $w_i$ summing to one on a finite index set $S$. Writing $p_i-b$ for the displacement vector from $b$ to $p_i$, for every base point $b$, the affine combination with those weights is the point obtained by translating $b$ by the vector $\sum_{i\in S}w_i(p_i-b)$.

Source: Mathlib, [`Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Combination.lean#L382 "Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one").
