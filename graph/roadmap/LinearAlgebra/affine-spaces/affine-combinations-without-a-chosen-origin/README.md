# Affine combinations without a chosen origin

Let points $p_i$ in an affine space over a ring have weights $w_i$ summing to one on a finite index set $S$. Writing $p_i-b$ for the displacement vector from $b$ to $p_i$, for every base point $b$, the affine combination with those weights is the point obtained by translating $b$ by the vector $\sum_{i\in S}w_i(p_i-b)$.

## Idea

Changing the reference point changes every displacement by the same vector. The sum of weights makes that change cancel the change of reference point.

## Statements

- [Computing an affine combination at any base point](computing-an-affine-combination-at-any-base-poin.md) (`Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one`)
