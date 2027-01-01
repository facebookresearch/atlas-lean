# Coalgebra morphisms preserve coalgebraic modal formulas

Let $T$ be a functor on sets and let each modal operator be interpreted by a [predicate lifting](predicate-liftings-and-coalgebraic-modal-logic.md) for $T$ of its arity. Let $f\colon(C,\gamma)\to(D,\delta)$ be a morphism of [$T$-coalgebras](coalgebra-of-a-set-endofunctor.md), and let $V_C$ and $V_D$ be valuations with $V_C(p)=f^{-1}[V_D(p)]$ for every propositional variable $p$.

Then for every modal formula $\varphi$ and every state $c\in C$,

$$
c\models\varphi\iff f(c)\models\varphi .
$$

In particular, behaviourally equivalent states of two $T$-coalgebras satisfy the same formulas without propositional variables.

## Depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

None.

## Expansion

Compare the statement with the cited section, in particular the treatment of propositional variables. The proof is one induction on formulas.

## Sources

- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628): Section 1.2, diagram (9) (not read; unverified), for the semantics and the invariance question.
- Both assertions are derived here.
