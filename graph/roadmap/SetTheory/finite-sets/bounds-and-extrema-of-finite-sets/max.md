# Maximum of a nonempty finite set

Let $\alpha$ be a linearly ordered type and $s$ a nonempty finite set of elements of $\alpha$. The *maximum* of $s$,
written $\max' s$, is its largest element, as an element of $\alpha$: it belongs to $s$, and every element of $s$ is at
most $\max' s$. Mathlib defines it as the supremum in $\alpha$ of the elements of $s$, which needs $s$ nonempty;
for a finite set that may be empty, Mathlib's `Finset.max` instead takes values in $\alpha$ with a least element
$\bot$ adjoined.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the definition: `Finset.max'`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean#L127-L135.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the maximum belonging to $s$ and bounding its elements: `Finset.max'_mem` and `Finset.le_max'`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean#L139-L145.
