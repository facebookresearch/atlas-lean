# A local sabotage formula for a world with its own spy world

For a propositional letter $s$ consider the formulas

$$
\beta=[sb](s\to\Diamond\neg\Diamond s),\qquad
\gamma=\Box(\neg s\wedge\Diamond s\wedge\beta)\wedge[sb][sb](s\to\Box\Diamond s),\qquad
\Gamma=\neg s\wedge\Diamond s\wedge\beta\wedge\Box(s\to\gamma)
$$

of the [local sabotage logic](relation-changing-modal-logics.md) $\mathcal{ML}(\langle sb\rangle)$, where $[sb]=\neg\langle sb\rangle\neg$. Let $\mathcal M=(W,R,V)$ be a model and $w\in W$. Then $\mathcal M,w\models\Gamma$ if and only if

- $w\notin V(s)$, and $w$ has exactly one successor $e$ in $V(s)$;
- $w$ is a successor of $e$;
- every successor $z$ of $e$ is not in $V(s)$, and $e$ is the only successor of $z$ in $V(s)$.

The world $e$ is the *spy world* of $w$. The successors of a spy world form a cluster of worlds with the same spy world; different worlds of the model may have different spy worlds.

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)

## Proof depends on

- [Delete rel](delete-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

First compare the formula with the structural constraints in R. A. Fervari's thesis *Relation-Changing Modal Logics*, Definition 5.1.1, p. 54. A good expansion separates the uniqueness of the spy world and the edge back, which follow from $\beta$ and the first part of $\gamma$, from the statement on the cluster, for which two edges are deleted.

## Sources

- The statement is derived here.
