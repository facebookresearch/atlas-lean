# Continuity of the planar random-cluster phase transition for q at most four

For cluster weights $1\le q\le4$ the planar random-cluster model has a continuous phase transition at its self-dual point: no infinite cluster, a unique critical measure, and crossing probabilities bounded away from zero and one at all scales.

**Theorem (Duminil-Copin–Sidoravicius–Tassion).** Let $q\in[1,4]$ and $p_c(q)=\sqrt q/(1+\sqrt q)$, and let $\phi^{\xi}_{p,q}$ denote the infinite-volume random-cluster measure on $\mathbb Z^2$ with boundary condition $\xi\in\{0,1\}$ (free or wired). Then:

1. $\phi^1_{p_c,q}(0\leftrightarrow\infty)=0$;
2. $\phi^0_{p_c,q}=\phi^1_{p_c,q}$, so there is a unique infinite-volume measure at criticality;
3. for every $\alpha>0$ there is $c=c(\alpha)>0$ such that for all $n\ge1$ and every boundary condition $\xi$ imposed on the boundary of the buffered box $[-n,(\alpha+1)n]\times[-n,2n]$, the finite-volume measure $\phi^\xi_{[-n,(\alpha+1)n]\times[-n,2n],p_c,q}$ gives the event of an open left-right crossing of the inner rectangle $[0,\alpha n]\times[0,n]$ a probability in $[c,1-c]$.

The cited result places the boundary condition at macroscopic distance $n$ from the inner rectangle; no statement is made here about crossings with boundary conditions imposed directly on the rectangle when $q=4$.

Consequently the $q$-state Potts model on $\mathbb Z^2$ has a continuous phase transition for $q\in\{2,3,4\}$.

## Expansion

Prove a dichotomy for planar self-dual random-cluster measures at criticality: either crossing probabilities of rectangles stay bounded away from 0 and 1 at all scales, or the probability of crossing under free boundary conditions decays exponentially in the scale. Rule out the second alternative for q <= 4 using a renormalization inequality between crossing probabilities at successive scales together with a lower bound from the parafermionic observable valid for q <= 4. Deduce equality of free and wired measures and absence of an infinite cluster from the bounded crossing probabilities via FKG and monotonicity.

## Depends on

- [Critical parameter $p_c(q)$ of the random-cluster model](../../../StatisticalMechanics/random-cluster-model/critical-point-of-the-random-cluster-model/the-critical-point-of-the-random-cluster-model/fk-pc.md)
- [Random-cluster measure increases stochastically in $p$ when $q \ge 1$](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/fk-monotone-in-p.md)

## Proof depends on

- [Random-cluster measure increases stochastically in $p$ when $q \ge 1$](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/fk-monotone-in-p.md)
- [FKG inequality](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)
- [Critical parameter $p_c(q)$ of the random-cluster model](../../../StatisticalMechanics/random-cluster-model/critical-point-of-the-random-cluster-model/the-critical-point-of-the-random-cluster-model/fk-pc.md)

## Sources

- H. Duminil-Copin, V. Sidoravicius and V. Tassion, Continuity of the phase transition for planar random-cluster and Potts models with 1 <= q <= 4, Communications in Mathematical Physics 349 (2017), 47-107, Theorems 2-4 and Proposition 2, <https://doi.org/10.1007/s00220-016-2759-8>.
