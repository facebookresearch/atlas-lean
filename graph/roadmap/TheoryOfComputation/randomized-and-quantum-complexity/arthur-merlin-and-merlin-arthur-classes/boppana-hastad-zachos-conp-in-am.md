# Boppana–Håstad–Zachos theorem: coNP ⊆ AM collapses the polynomial hierarchy to Σ₂ᵖ

If every $\mathsf{coNP}$ language has a constant-round Arthur–Merlin proof, then the entire polynomial hierarchy collapses to its second level.

**Theorem (Boppana, Håstad, and Zachos, 1987).** If $\mathsf{coNP} \subseteq \mathsf{AM}$, then

$$
\mathsf{PH} = \Sigma_2^p = \Pi_2^p = \mathsf{AM}.
$$

In particular, since Graph Isomorphism lies in $\mathsf{NP} \cap \mathsf{coAM}$, Graph Isomorphism cannot be $\mathsf{NP}$-complete under polynomial-time many-one reductions unless the polynomial hierarchy collapses to $\Sigma_2^p$.

## Depends on

- [The class $\mathsf{AM}$ (Arthur–Merlin)](../../complexity-classes/time-and-space-complexity-classes/am.md)
- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)
- [Graph isomorphism is in NP and coAM](../graph-isomorphism-and-arthur-merlin-proofs/graph-iso-in-np-coam.md)

## Proof depends on

- [AM is contained in $\Pi_2^p$ (Babai)](am-subset-pi2.md)
- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)

## Expansion

Assume $\mathsf{coNP} \subseteq \mathsf{AM}$. Show that $\Pi_2^p \subseteq \mathsf{AM}$ by replacing the inner $\mathsf{coNP}$ predicate of a $\Pi_2^p$ formula with an amplified $\mathsf{AM}$ protocol (producing an $\mathsf{MAM}$ protocol) and collapsing $\mathsf{MAM}$ into $\mathsf{AM}$ via the Babai–Moran round-swap lemma. Combine $\Pi_2^p \subseteq \mathsf{AM}$ with $\mathsf{AM} \subseteq \Pi_2^p$ and closure under complement to deduce $\Sigma_2^p = \Pi_2^p$ and hence $\mathsf{PH} = \Sigma_2^p$. Deduce the Graph Isomorphism corollary from $\mathsf{GI} \in \mathsf{coAM}$.

## Sources

- R. B. Boppana, J. Håstad, and S. Zachos, "Does co-NP have short interactive proofs?", *Information Processing Letters* 25(2) (1987), 127–132.
