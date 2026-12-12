# Computing common knowledge on finite models

The computation takes a finite epistemic model, a finite group $G$ and a decidable set $S$ of
worlds. For example, $S$ can be the set of worlds satisfying an announcement-free formula,
obtained by evaluating its subformulas. The iteration takes $S$ as input; evaluation of public
announcements is outside this topic.

- [Finite stages of the common-knowledge iteration](common-knowledge-stages.md)
- [The common-knowledge stage operator is monotone](common-knowledge-stage-operator-is-monotone.md)
- [The common-knowledge stages form a decreasing chain](common-knowledge-stages-decrease.md)
- [The iteration stabilizes within the number of worlds](common-knowledge-iteration-stabilizes.md)

The output is the first stage equal to its successor. Equivalently, apply the
[finite greatest-fixed-point computation](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin.md)
to the monotone map $X \mapsto S \cap E_G(X)$. That computation starts at $W$ rather than $S$,
but its first application yields $S$, so it reaches the same stable set. If $G$ is empty, the
condition on successors is vacuous and the iteration returns $S$ immediately.
