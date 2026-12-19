# Continuous dependence at right multiple impacts

Consider the frictionless contact problem on $[0,T]$, $T>0$, with real-analytic gaps $\phi_\alpha$, kinetic matrix $M$ and force $f$, and independent active differentials. Take as impact law the Moreau impact map $F_e$ for a fixed $e\in[0,1]$, and assume that it is a compatible frictionless impact law. Assume $f$ is globally Lipschitz in position and velocity, uniformly in time, and that every admissible initial state has a solution on all of $[0,T]$, which is then unique.

Fix an admissible initial state $(q_0,v_0)$ with motion $q$. Suppose that at every time $t$ and for any **distinct** constraints $\alpha,\beta$ active at $q(t)$, the two differentials are orthogonal in the inverse kinetic metric:

$$
d\phi_\alpha(q(t))^\top M(q(t))^{-1}d\phi_\beta(q(t))=0,
$$

with covectors represented as columns. There is no angle condition at times with fewer than two active constraints. Then the map taking an admissible initial state to its position path is continuous at $(q_0,v_0)$ for the Euclidean topology on initial states and the uniform norm on $C([0,T];\mathbb R^d)$.

## Depends on

- [Frictionless contact initial value problem](frictionless-contact-initial-value-problem.md)
- [Admissible states for unilateral constraints](admissible-states-for-unilateral-constraints.md)
- [Compatible frictionless impact law](compatible-frictionless-impact-law.md)
- [Moreau impact map](moreau-impact-map.md)
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md)

## Proof depends on

- [Maximal motion for analytic contact data](maximal-motion-for-analytic-contact-data.md)

## Expansion

Obtain compactness of the positions for converging admissible data on the common interval. Identify the limit of the reaction measures and recover the Moreau law at a cluster of impacts using the pairwise orthogonality along the reference path. Use uniqueness to identify the limiting motion and pass from subsequences to uniform convergence.

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=9), *C. R. Mécanique* 346 (2018), §4.3, Proposition 1, pp. 230–231, including (5) and the explanation of right angles on p. 231, for the hypotheses and conclusion in the space of continuous paths; §4.2, equation (4), p. 229, for the law. The survey credits Ballard, reference [9], p. 236 (not read; unverified).
