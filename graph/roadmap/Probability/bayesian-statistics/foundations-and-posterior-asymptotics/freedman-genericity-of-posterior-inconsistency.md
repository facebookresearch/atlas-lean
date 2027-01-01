# Freedman's theorem: posterior inconsistency is topologically generic

For i.i.d. sampling from an unknown distribution on the positive integers, the pairs of truth and prior for which the posterior is consistent form a meagre set.

**Theorem (Freedman).** Let $\Theta$ be the set of probability distributions on $\mathbb{N}=\{1,2,\dots\}$ with the topology of weak convergence, and let $\mathcal{M}(\Theta)$ be the set of Borel probability measures on $\Theta$, also with the weak topology. For $\theta\in\Theta$ and $\Pi\in\mathcal{M}(\Theta)$ say that $(\theta,\Pi)$ is consistent if, for $X_1,X_2,\dots$ i.i.d. with law $\theta$, the posterior $\Pi(\cdot\mid X_1,\dots,X_n)$, defined as $\Pi$ itself when the observed string has probability zero under the prior, converges weakly to $\delta_\theta$ almost surely. Then the set of consistent pairs is of the first category in $\Theta\times\mathcal{M}(\Theta)$.

By Doob's theorem every prior is consistent at $\Pi$-almost every $\theta$, so the two results together show that "almost every truth under the prior" and "topologically typical truth" disagree in infinite-dimensional models.

## Expansion

Set up the Polish spaces $\Theta$ and $\mathcal{M}(\Theta)$ and the posterior map for discrete observations, which has explicit likelihoods $\prod_i\theta(X_i)$. Show that the set of consistent pairs is contained in a countable union of closed sets with empty interior: approximate any pair by pairs with a slightly perturbed prior that still charges neighbourhoods of the truth weakly, but whose posterior concentrates near a fixed wrong distribution on selected samples. The core lemma constructs priors for which the posterior converges to a point different from the truth along a subsequence with positive probability.

## Depends on

- [Doob's posterior consistency theorem](doob-posterior-consistency-theorem.md)

## Proof depends on

- [Doob's posterior consistency theorem](doob-posterior-consistency-theorem.md)

## Sources

- D. A. Freedman, *On the asymptotic behavior of Bayes estimates in the discrete case II*, Annals of Mathematical Statistics 36(2) (1965), 454–456, <https://doi.org/10.1214/aoms/1177700155>.
- D. A. Freedman, *On the asymptotic behavior of Bayes' estimates in the discrete case*, Annals of Mathematical Statistics 34(4) (1963), 1386–1403, <https://doi.org/10.1214/aoms/1177703871>.
