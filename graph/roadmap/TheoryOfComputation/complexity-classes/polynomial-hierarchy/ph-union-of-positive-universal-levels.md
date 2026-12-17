# The polynomial hierarchy is the union of the positive universal levels

Define $\mathsf{PH}$ as the union of the existential levels $\Sigma_k^p$ over all natural
numbers $k$, including zero. Then

$$
\mathsf{PH}=\bigcup_{k\ge 1}\Pi_k^p.
$$

Each $\Sigma_k^p$ lies in $\Pi_{k+1}^p$, so even the zero existential level is in the displayed
union. Conversely, if $k\ge 1$, the complement of a problem in $\Pi_k^p$ is in $\Sigma_k^p$ and
hence in $\Pi_{k+1}^p$. Complementing again places the original problem in $\Sigma_{k+1}^p$.

## Depends on

- [The polynomial hierarchy](../time-and-space-complexity-classes/ph.md)
- [The universal levels of the polynomial hierarchy](../time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Universal levels are complements of the existential levels](universal-level-as-complement.md)
- [Each existential level lies in the next universal level](existential-level-next-universal.md)

## Sources

- Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17:
  The Polynomial Hierarchy, TU Dresden, 11 December 2023,
  <https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf>, slide 14 after
  Theorem 17.7, for the union of the positive levels.
- The zero existential level is contained in the first universal level by the $k=0$ case of
  [`Cslib.PolynomialHierarchyCollapseWanted.sigma_subset_pi_succ`](https://github.com/facebookresearch/atlas-lean/blob/fa16442af9f88405d3cddad18a5dcbd03535a642/CSLibExt/Complexity/KeyTheorems/PolynomialHierarchyCollapse.lean#L333-L350).
  This module-private Lean proof settles the implication that including the zero existential
  level does not change the positive-universal union.
