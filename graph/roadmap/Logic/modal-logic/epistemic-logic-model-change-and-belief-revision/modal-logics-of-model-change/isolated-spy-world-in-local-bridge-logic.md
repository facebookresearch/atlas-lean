# A local bridge formula for exactly one isolated spy world

For a propositional letter $s$ let $\sigma$ be the formula

$$
\neg s\ \wedge\ \Box\Box\neg s\ \wedge\ [br]\Box\neg s\ \wedge\ \langle br\rangle\bigl(s\wedge\Box\bot\wedge[br](s\to\Diamond s)\bigr)
$$

of the [local bridge logic](relation-changing-modal-logics.md) $\mathcal{ML}(\langle br\rangle)$, where $[br]=\neg\langle br\rangle\neg$. Let $\mathcal M=(W,R,V)$ be a model and $a\in W$. Then $\mathcal M,a\models\sigma$ if and only if

- there is exactly one world $e\in W$ with $e\in V(s)$, and $e\ne a$;
- no edge of $R$ begins or ends at $e$.

So one formula of $\mathcal{ML}(\langle br\rangle)$, true at a single world, restricts all worlds of the model: the diamond $\Diamond$ reaches the successors of a world and $\langle br\rangle$ reaches all other worlds.

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)

## Proof depends on

- [Add rel](add-rel.md)

## Expansion

A good expansion separates the first three conjuncts, by which no edge ends at a world marked $s$, from the last one, in which a new edge from $e$ to itself is the only way to give a marked world a marked successor.

## Sources

- The statement is derived here.
