# Canonical probabilities from an energy histogram

Let $X$ be a finite nonempty set of microstates and $K$ a positive integer. Give each $x\in X$ a label $b(x)\in\{0,\ldots,K-1\}$, and give label $j$ a real energy $e_j$. Assume $E(x)=e_{b(x)}$. Let $g_j$ count the states with label $j$. Fix inverse temperature $\beta>0$ and write $p(x)=e^{-\beta E(x)}/Z$ for the canonical probability of a microstate.

The partition function, probability of a label, and mean energy of the whole system are determined by these integer counts:

$$
Z=\sum_{j=0}^{K-1}g_j e^{-\beta e_j}>0,\qquad
\Pr(b=j)=\frac{g_j e^{-\beta e_j}}{Z},\qquad
U=\frac{\sum_{j=0}^{K-1}g_j e_j e^{-\beta e_j}}{Z}.
$$

When the $e_j$ are distinct, the label probability is the probability of energy $e_j$. For every real $a$, $\Pr(E=a)=\sum_{j:e_j=a}\Pr(b=j)$, with an empty sum equal to zero. An empty label has probability zero; there is no division by $g_j$.

## Count first, reweight second

Given an enumeration of $X$ containing every state exactly once, start all $K$ counters at zero. On visiting $x$, increment only counter $b(x)$. After any prefix, counter $j$ is the number of visited states with label $j$: the empty prefix has zero counts, and the next state belongs to exactly one label. Thus the final counts are independent of the enumeration order and sum to $|X|$. Only the integer labels need an equality test, not the real energies. Fixed counts can be reused at different temperatures if the labels and energies stay fixed.

To prove the formulas, group the finite Boltzmann sum by label. Each of the $g_j$ summands in label $j$ has weight $e^{-\beta e_j}$. There is at least one state and every weight is positive, so the denominator is nonzero. Summing the normalized weights of the states in one label gives the middle formula. The same grouping with each weight multiplied by its energy gives the last formula.

For example, take labels $0,1,2$ with energies $0,\epsilon,2\epsilon$, $\epsilon>0$, and three states with labels $0,1,1$. Writing $q=e^{-\beta\epsilon}$ gives counts $(1,2,0)$, $Z=1+2q$ and $U=2\epsilon q/(1+2q)$. The two states in label $1$ each have probability $q/(1+2q)$, while the label has twice that probability.

## Remarks

The source's claims beyond the statement above. After equation (1.31) ("A Comment on the Microcanonical vs Canonical Ensembles"), Tong writes the partition function as a sum over distinct energy levels, $Z=\sum_{\{E_i\}}\Omega(E_i)e^{-\beta E_i}$.

## Expansion

Statement prerequisites:

- [Partition function of a finite system](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)
- [Boltzmann probability of a state](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)
- [Mean energy of the Boltzmann distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/mean-energy.md)

Proof prerequisites:

- [Positive partition function on a nonempty state space](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function-pos.md)
- [Boltzmann probability of a state](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)
- [Mean energy as a weighted sum divided by the partition function](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/mean-energy-eq-div.md)

## Sources

- David Tong, *Statistical Physics*, [§1.3.1, equations (1.21)–(1.22)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1), and [§1.3.2, “Energy and Fluctuations”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS2), for the individual state weights, normalization and mean.
- [Finite sums grouped by fibers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L279-L291): the additive forms of the fiberwise identities regroup the two weighted sums. Use the whole finite set of states and the given integer label map.
- Tong, [“A Comment on the Microcanonical vs Canonical Ensembles,” following equation (1.31)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSSx3), for the exact regrouping by energy degeneracy. No dominant-level or large-system approximation is used here.
