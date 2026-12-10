# A subgroup whose index is the smallest prime factor of the group order is normal

Let $G$ be a group and $H$ a [subgroup](../../group-basics/subgroup.md) of $G$. Write $|G|$ for the number of elements of $G$, taken to be $0$ when $G$ is infinite, and $\operatorname{minFac}(n)$ for the smallest prime factor of a natural number $n \ge 2$, with the conventions $\operatorname{minFac}(0) = 2$ and $\operatorname{minFac}(1) = 1$. If the [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) $[G : H]$ equals $\operatorname{minFac}(|G|)$, then $H$ is a [normal subgroup](../../group-basics/normal-subgroup.md) of $G$.

For a finite group with more than one element, the hypothesis says that $[G : H]$ is the smallest prime dividing $|G|$. For an infinite group it says that $[G : H] = 2$, and for the trivial group that $[G : H] = 1$.

## Remarks

Conrad (Theorem 6.15, pp. 26–27) states the result for a finite group $G$ with $|G| > 1$: every subgroup whose index is the smallest prime factor of $|G|$ is normal. For an infinite group the statement above is [A subgroup of index two is normal](../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md).

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 6.15 and its proof, pp. 26–27, for a finite group with more than one element; the other cases are settled by the credited declaration.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.normal_of_index_eq_minFac_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/IndexNormal.lean#L59 "Subgroup.normal_of_index_eq_minFac_card"), in `Mathlib.GroupTheory.IndexNormal`.
