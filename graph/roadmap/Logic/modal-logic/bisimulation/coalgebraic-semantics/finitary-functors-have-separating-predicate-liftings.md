# The finite-arity predicate liftings of a finitary functor separate one-step behaviours over nonempty sets

Let $T$ be a [finitary functor on sets](finitary-functor-on-sets.md), let $X$ be a nonempty set and let $t,t'\in TX$ be distinct. Then there are an integer $n\ge0$, an $n$-ary [predicate lifting](predicate-liftings-and-coalgebraic-modal-logic.md) $\lambda$ for $T$ and subsets $A_1,\dots,A_n\subseteq X$ such that $t\in\lambda_X(A_1,\dots,A_n)$ and $t'\notin\lambda_X(A_1,\dots,A_n)$.

So the set of all predicate liftings for $T$ of finite arity is separating on every nonempty set. The empty set has to be excluded: if $T\emptyset$ has two elements and $TX$ has one element for every $X\neq\emptyset$, then $T$ is finitary, but no predicate lifting distinguishes the two elements of $T\emptyset$.

## Depends on

- [Finitary functor on sets](finitary-functor-on-sets.md)
- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

- [Predicate liftings of arity $n$ correspond to subsets of $T(\{0,1\}^n)$](predicate-liftings-and-subsets-of-one-step-behaviours.md)

## Expansion

Compare the statement with the cited corollary for $\kappa=\omega$, in particular how the source treats the empty set. The listed prerequisites suffice for the proof.

## Sources

- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Corollary 38 (not read; unverified), for the question of a separating set of polyadic liftings.
- The statement in this form and the remark on the empty set are derived here.
