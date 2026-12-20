# Boppana–Håstad–Zachos theorem: $\mathsf{coNP} \subseteq \mathsf{AM}$ collapses the polynomial hierarchy to $\Sigma_2^p$

If every $\mathsf{coNP}$ language has a constant-round Arthur–Merlin proof, then the polynomial hierarchy collapses to its second level.

**Theorem (Boppana, Håstad, and Zachos, 1987).** If $\mathsf{coNP} \subseteq \mathsf{AM}$, then

$$
\mathsf{PH} = \Sigma_2^p = \Pi_2^p = \mathsf{AM}.
$$

## Depends on

- [The class $\mathsf{AM}$ (Arthur–Merlin)](../../../complexity-classes/time-and-space-complexity-classes/am.md)
- [The class coNP](../../../complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The polynomial hierarchy](../../../complexity-classes/time-and-space-complexity-classes/ph.md)
- [The class $\Sigma_k^p$](../../../complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../../complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [AM is contained in $\Pi_2^p$ (Babai)](am-subset-pi2.md)
- [Babai–Moran collapse theorem for constant-round Arthur–Merlin protocols](babai-moran-am-collapse.md)
- [Collapse of the polynomial hierarchy to a level](../../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)

## Expansion

Add a planned proof-prerequisite page for $\mathsf{AM}$ error amplification (reducing soundness error below $2^{-p(n)}$ by parallel repetition). Assume $\mathsf{coNP} \subseteq \mathsf{AM}$. Given any language $L \in \Sigma_2^p$ (so $x \in L \iff \exists y \, \forall z \, R(x, y, z)$, where the inner $\forall z \, R(x, y, z)$ predicate lies in $\mathsf{coNP}$), replace the inner $\mathsf{coNP}$ predicate by an amplified $\mathsf{AM}$ protocol: Merlin sends $y$, Arthur sends random coins $r$, and Merlin sends the $\mathsf{AM}$ proof, giving an $\mathsf{MAM}$ protocol. Prepending a dummy Arthur message puts $\Sigma_2^p \subseteq \mathsf{MAM} \subseteq \mathsf{AM}[4] = \mathsf{AM}$ by [the Babai–Moran collapse theorem](babai-moran-am-collapse.md). Combining $\Sigma_2^p \subseteq \mathsf{AM}$ with [$\mathsf{AM} \subseteq \Pi_2^p$](am-subset-pi2.md) gives $\Sigma_2^p \subseteq \Pi_2^p$; by complementation duality, $\Sigma_2^p = \Pi_2^p$, so [the polynomial-hierarchy collapse theorem](../../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md) yields $\mathsf{PH} = \Sigma_2^p = \Pi_2^p$, and the chain $\Sigma_2^p \subseteq \mathsf{AM} \subseteq \Pi_2^p = \Sigma_2^p$ shows that both also equal $\mathsf{AM}$. (The corollary that Graph Isomorphism is not $\mathsf{NP}$-complete unless $\mathsf{PH}$ collapses follows separately from $\mathsf{GNI} \in \mathsf{AM}$ ([Graph Non-Isomorphism in $\mathsf{AM}$](../graph-isomorphism-and-arthur-merlin-proofs/graph-noniso-in-am.md)) and closure of $\mathsf{AM}$ under polynomial-time many-one reductions.)

## Sources

- R. B. Boppana, J. Håstad, and S. Zachos, "Does co-NP have short interactive proofs?", *Information Processing Letters* 25(2) (1987), 127–132, Theorem 2.3.
