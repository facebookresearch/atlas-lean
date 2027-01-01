# Finitary functor on sets

A functor $T$ from sets to sets is **finitary** if for every set $X$ and every $t\in TX$ there is a finite subset $Y\subseteq X$, with inclusion $i\colon Y\to X$, such that $t$ lies in the image of $Ti\colon TY\to TX$.

Every functor on sets that preserves directed colimits is finitary in this sense, because a set is the directed union of its finite subsets.

- The finite powerset functor $\mathcal P_{\mathrm{fin}}$ and the functor of finitely supported probability distributions are finitary.
- The powerset functor $\mathcal P$ is not finitary: for infinite $X$ the element $X\in\mathcal PX$ is not in the image of $\mathcal PY$ for any finite $Y\subseteq X$.

## Depends on

None.

## Expansion

Compare the definition with the cited one, which concerns $\kappa$-accessible functors for a regular cardinal $\kappa$, for $\kappa=\omega$.

## Sources

- L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441, Springer, 2005, 440–454, [doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28): Definition 4 (not read; unverified), for the notion of an accessible functor.
