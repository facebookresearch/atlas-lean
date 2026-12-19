# Continuous dependence at right multiple impacts

This is a restricted form of Proposition 1 of Ballard and Charles. Consider the frictionless contact problem on $[0,T]$, $T>0$, with real-analytic gaps $\phi_\alpha$, kinetic matrix $M$ and force $f$, and independent active differentials. Take as impact law the Moreau impact map $F_e$ for a fixed $e\in[0,1]$, and require compatibility at **every feasible configuration and for every input velocity**, not just at incoming traces realized by solutions. Assume $f$ is globally Lipschitz in position and velocity, uniformly in time, and assume separately that every admissible initial state has a solution on the common interval $[0,T]$. Neither this existence assumption nor the all-input condition is inferred here from the hypotheses printed in Proposition 1.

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

- [Maximal motion for analytic contact data](maximal-motion-for-analytic-contact-data.md): uniqueness of the identified solution, not compactness or passage through impacts.
- [Arzelà–Ascoli for curves on a compact interval](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/arzela-ascoli-for-curves-on-a-compact-interval.md): extract a uniformly converging subsequence after establishing uniform bounds and equicontinuity.
- [Vague convergence on compactly supported tests](../../../../../MeasureTheory/measures/regular-measures/vague-limits-of-euclidean-radon-measures/vague-convergence-on-compactly-supported-tests.md): test reaction measures on the interior of the time interval.
- [Vague subsequence compactness from local mass bounds](../../../../../MeasureTheory/measures/regular-measures/vague-limits-of-euclidean-radon-measures/vague-subsequence-compactness-from-local-mass-bounds.md): extract subsequences for the nonnegative reactions after local mass estimates and localization by compactly supported cutoffs.
- [Moreau decomposition](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/moreau-decomposition.md): resolve the admissible and polar components in the kinetic metric when identifying the outgoing trace.

## Expansion

For converging admissible data, obtain uniform position and velocity bounds near the reference motion and control the variation of momentum and the reaction masses. Extract uniformly converging positions and vaguely converging reactions on interior tests. Pass to the momentum equation and prove that limiting reactions are supported on contact times. Check the initial outgoing trace separately.

At each cluster of impacts, identify the limiting incoming and outgoing traces. Use the orthogonality of distinct active normals along the reference motion to recover the restitution rule component by component and the unchanged tangential velocity. Vague convergence alone does not identify those traces. Use uniqueness to identify each limit on successive intervals and then obtain uniform convergence of the whole sequence.

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=9), *C. R. Mécanique* 346 (2018), §4.3, Proposition 1, pp. 230–231, including (5) and the explanation of right angles on p. 231, for the position-continuity conclusion under the right-angle condition, with the two extra restrictions above; §4.2, equation (4), p. 229, for the law. The survey credits Ballard, reference [9], p. 236 (not read; unverified).
