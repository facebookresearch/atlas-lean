# Predicate liftings of arity $n$ correspond to subsets of $T(\{0,1\}^n)$

Let $T$ be a functor on sets and $n\ge0$ an integer. For subsets $A_1,\dots,A_n$ of a set $X$ let $\chi_{A_1,\dots,A_n}\colon X\to\{0,1\}^n$ be the map whose $i$-th coordinate at $x$ is $1$ exactly when $x\in A_i$. Put $\pi_i=\{v\in\{0,1\}^n:v_i=1\}$.

The map $\lambda\mapsto\lambda_{\{0,1\}^n}(\pi_1,\dots,\pi_n)$ is a bijection from the $n$-ary [predicate liftings](predicate-liftings-and-coalgebraic-modal-logic.md) for $T$ onto the subsets of $T(\{0,1\}^n)$. Its inverse sends $S\subseteq T(\{0,1\}^n)$ to the lifting

$$
\lambda^S_X(A_1,\dots,A_n)=\{t\in TX:T(\chi_{A_1,\dots,A_n})(t)\in S\}.
$$

In particular the $n$-ary predicate liftings for $T$ form a set. For $n=0$ the set $\{0,1\}^0$ has one element.

## Depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

None.

## Expansion

Find where the cited paper states this correspondence and compare the conventions. The proof is an instance of the Yoneda lemma for the contravariant powerset functor.

## Sources

- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Definitions 33–34 (not read; unverified), for predicate liftings of arbitrary arity.
- The correspondence is derived here.
