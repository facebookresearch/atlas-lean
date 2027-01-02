# Unary predicate liftings do not separate the double finite powerset functor

Let $T=\mathcal P_{\mathrm{fin}}\mathcal P_{\mathrm{fin}}$, where $\mathcal P_{\mathrm{fin}}X$ is the set of finite subsets of $X$ and $\mathcal P_{\mathrm{fin}}f$ takes direct images. Let $X=\{1,2,3\}$ and

$$
t=\{\{1\},\{1,2,3\}\},\qquad t'=\{\{1\},\{1,2\},\{1,2,3\}\}
$$

in $TX$. Then $t\ne t'$, but $t\in\lambda_X(A)\iff t'\in\lambda_X(A)$ for every unary [predicate lifting](predicate-liftings-and-coalgebraic-modal-logic.md) $\lambda$ for $T$ and every $A\subseteq X$. Hence no set of unary predicate liftings for $\mathcal P_{\mathrm{fin}}\mathcal P_{\mathrm{fin}}$ is separating.

## Depends on

- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

- [Predicate liftings of arity $n$ correspond to subsets of $T(\{0,1\}^n)$](predicate-liftings-and-subsets-of-one-step-behaviours.md)

## Expansion

Compare the witness with the one in the cited example. The proof is a finite check over the eight subsets of $X$.

## Sources

- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Example 19.4 (not read; unverified), for the claim that the double finite powerset functor has no separating set of unary liftings.
- The witness and its verification are derived here.
