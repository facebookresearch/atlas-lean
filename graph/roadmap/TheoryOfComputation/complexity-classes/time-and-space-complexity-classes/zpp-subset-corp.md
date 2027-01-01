# ZPP is contained in coRP

Every decision problem in $\mathsf{ZPP}$ lies in
$\mathsf{coRP}$, that is, $\mathsf{ZPP} \subseteq \mathsf{coRP}$.

## Remarks

[$\mathsf{ZPP}$](zpp.md) is the intersection of $\mathsf{RP}$ and $\mathsf{coRP}$, so this is an instance of a general fact: for any two sets $s, t \subseteq \alpha$, their intersection satisfies $s \cap t \subseteq t$.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Definition 7.2.
- Mathlib, [`Set.inter_subset_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L802 "Set.inter_subset_right"), for the remark.
