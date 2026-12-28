# Expressivity of coalgebraic modal logic for finitary functors

Let $T$ be a [finitary functor on sets](finitary-functor-on-sets.md) and let $\Lambda$ be a set of [predicate liftings](predicate-liftings-and-coalgebraic-modal-logic.md) for $T$ of finite arity that is separating on nonempty sets: for every nonempty set $X$ and all $t\neq t'$ in $TX$ there are $\lambda\in\Lambda$, of some arity $n$, and $A_1,\dots,A_n\subseteq X$ such that exactly one of $t$ and $t'$ lies in $\lambda_X(A_1,\dots,A_n)$. Take one modal operator for each element of $\Lambda$, and let formulas be built without propositional variables from the constant $\bot$ by negation, binary conjunction and the modal operators.

Let $c$ and $d$ be states of $T$-coalgebras $(C,\gamma)$ and $(D,\delta)$. If $c$ and $d$ satisfy the same formulas, then $c$ and $d$ are [behaviourally equivalent](coalgebra-of-a-set-endofunctor.md).

Such a set $\Lambda$ exists for every finitary $T$, namely the set of all predicate liftings for $T$ of finite arity.

## Depends on

- [Finitary functor on sets](finitary-functor-on-sets.md)
- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Coalgebra morphisms preserve coalgebraic modal formulas](coalgebra-morphisms-preserve-modal-formulas.md)
- [Predicate liftings of arity $n$ correspond to subsets of $T(\{0,1\}^n)$](predicate-liftings-and-subsets-of-one-step-behaviours.md)
- [The finite-arity predicate liftings of a finitary functor separate one-step behaviours over nonempty sets](finitary-functors-have-separating-predicate-liftings.md)

## Expansion

Compare the statement with the cited theorem for $\kappa=\omega$. A formal proof uses the coproduct of two coalgebras and the quotient of a coalgebra by an equivalence that respects its structure.

## Remarks

The source's claims beyond the statement above.

- Kurz writes that modal logic characterises bisimilarity on finitely branching systems, and on all systems when infinitary conjunctions are allowed (Section 1.2 (not read; unverified)). For image-finite systems compare the [Hennessy–Milner theorem](../../../../ComputerScience/process-calculi/hennessy-milner-logic/hennessy-milner-theorem.md).

## Sources

- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Definition 12 and Theorem 35 (not read; unverified), for the notion of an expressive language and the question.
- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628): Section 1.2, and Section 1.5, paragraph "Coalgebras and Modal Logic" (not read; unverified), for the remark and for the existence of such a logic for every finitary functor.
- The theorem in this form is derived here.
