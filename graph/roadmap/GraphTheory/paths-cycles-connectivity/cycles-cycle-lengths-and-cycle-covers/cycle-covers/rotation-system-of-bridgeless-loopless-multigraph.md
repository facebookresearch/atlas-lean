# A bridgeless loopless multigraph admits a rotation system

Every finite bridgeless loopless multigraph admits a rotation system. This is one cyclic permutation of the incident half-edges at each vertex of positive degree, combined into a fixed-point-free permutation of the entire half-edge set. Isolated vertices have empty fibers.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md)

## Proof depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md): the cut of a vertex subset and bridgelessness, applied to the cut of a single vertex.
- [Counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md): the edges of the cut of $\{v\}$ correspond bijectively to the half-edges of the fiber of $v$, so both have the same number of elements.
- A finite set is the set of elements of a list without repetitions (Mathlib, `Finset.exists_list_nodup_eq`), whose length is the size of the set (Mathlib, `List.toFinset_card_of_nodup`).
- The permutation that moves each entry of a list without repetitions to the next one, cyclically, is a cycle when the list has at least two entries (Mathlib, `List.formPerm`, `List.isCycle_formPerm`), its support is the set of entries (Mathlib, `List.support_formPerm_of_nodup`), it maps entries to entries (Mathlib, `List.formPerm_apply_mem_of_mem`) and fixes every other element (Mathlib, `List.formPerm_apply_of_notMem`).
- Permutations with disjoint supports are disjoint and commute (Mathlib, `Equiv.Perm.disjoint_iff_disjoint_support`, `Equiv.Perm.Disjoint.commute`), so their product $R$ is defined in any order (Mathlib, `Finset.noncommProd`) and has as support the union of their supports (Mathlib, `Equiv.Perm.support_noncommProd`), which gives fixed-point-freeness. Splitting off one factor, $R=R_v\,s_v$ with $R_v$ the product of the other factors (Mathlib, `Finset.noncommProd_erase_mul`), and $(R_vs_v)(h)=R_v(s_v(h))$ (Mathlib, `Equiv.Perm.mul_apply`), so $R$ agrees with $s_v$ on the fiber $H_v$, which $R_v$ fixes pointwise.

## Expansion

- Formalize the statement, derived here.

## Sources

The [rotation system definition](rotation-systems-and-cubic-expansion.md) supplies the convention on half-edges.

The existence statement is derived here.
