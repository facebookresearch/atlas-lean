# Poisson time change by a continuous random compensator

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\Pr)$ be a filtered probability space and $N$ an adapted counting process with $N_0=0$, right-continuous paths and unit jumps. Let $A$ be a continuous $(\mathcal F_t)$-compensator of $N$: it is adapted, nondecreasing, starts at zero and $N-A$ is a local martingale. Assume $A_t\to\infty$ almost surely as $t\to\infty$.

The target is a unit-rate Poisson process $(N_{\tau_u})_{u\ge0}$ for the inverse clock

$$
\tau_u=\inf\{t\ge0:A_t>u\},\qquad u\ge0.
$$

The count is set to zero on the null set where the clock fails to diverge. Strict increase of $A$ and the true martingale property of $N-A$ are not hypotheses.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)

## Proof depends on

- [Martingales under the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)
- [Localization at inverse levels of a continuous compensator](localization-at-inverse-compensator-levels.md)
- [Independent Poisson increments relative to the given filtration](independent-poisson-increments-relative-to-the-given-filtration.md) for the clock $\Lambda(u)=u$

## Expansion

- A source covering the random time change with a local martingale and a diverging continuous clock.
- Usual augmentation for the local martingale and its localizing sequence.
- The right inverse on flat intervals and the unit-rate case of the deterministic characterization.

## Sources

- P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer (1981), Chapter II (not read; unverified).
- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [p. 191, footnote](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=2), for the inverse convention only.
- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [§§3.1–3.3, pp. 206–211](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=14), for the compensator convention.
