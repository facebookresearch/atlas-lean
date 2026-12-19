# Weak limits of martingale transport plans

1. A coupling $\pi$ of two probability measures with finite first moment is a [martingale transport plan](martingale-transport-plans.md) if and only if $\int \Delta(x)(y - x)\,d\pi(x, y) = 0$ for every bounded continuous $\Delta : \mathbb R \to \mathbb R$.
2. For probability measures $\mu, \nu$ on $\mathbb R$ with finite first moment, $\Pi_M(\mu, \nu)$ is compact for weak convergence. More generally, if $(\mu_n)$ are finitely supported measures with $\mu_n \to \mu$ weakly and $\mu_n \preceq_C \nu$ for every $n$ (as in the proof of Theorem 2.6 of Beiglböck and Juillet), then $\Pi_M(\mu, \nu) \cup \bigcup_n \Pi_M(\mu_n, \nu)$ is compact for weak convergence, and every sequence $\pi_n \in \Pi_M(\mu_n, \nu)$ has a subsequence converging weakly to an element of $\Pi_M(\mu, \nu)$.

## Depends on

- [Martingale transport plans](martingale-transport-plans.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Lower semicontinuity of the total cost](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/lower-semicontinuous-lintegral.md)
- [The set of couplings is closed](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/is-closed-set-of-is-coupling.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Proof

*Part 1.* Let $\mu$ be the first marginal, $(\pi_x)$ a disintegration, and $m(x) = \int (y - x)\,d\pi_x(y)$, which is $\mu$-integrable. Then $\int \Delta(x)(y - x)\,d\pi = \int \Delta\, m\,d\mu$, and $\pi$ is a martingale plan exactly when $m = 0$ $\mu$-almost everywhere. If $\int \Delta m\,d\mu = 0$ for all bounded continuous $\Delta$, apply this to continuous $\Delta_k \downarrow 1_{[a, b]}$ with values in $[0, 1]$; dominated convergence gives $\int_{[a, b]} m\,d\mu = 0$ for all $a \le b$. The closed intervals form a π-system generating the Borel sets, so the finite signed measure $m\,d\mu$ vanishes and $m = 0$ almost everywhere. The converse is immediate.

*Part 2.* For $\rho \preceq_C \nu$, convexity of $x \mapsto (|x| - b)^+$ gives $\int (|x| - b)^+\,d\rho \le \int (|x| - b)^+\,d\nu \to 0$ as $b \to \infty$, so the marginals $\{\mu, \nu\} \cup \{\mu_n\}$ are uniformly integrable and tight. Prokhorov's theorem gives weak sequential compactness of the couplings, continuous projections identify the limit marginals as $(\mu, \nu)$, and truncation $T_{2b}$ together with uniform integrability passes $\int \Delta(x)(y - x)\,d\pi_n = 0$ to the limit, so the weak limit lies in $\Pi_M(\mu, \nu)$ by part 1.

## Sources

- M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices: a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, <https://doi.org/10.1007/s00780-013-0205-8>, read from the copy that the first author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file BHLP_05_21.pdf): Lemma 2.3 and Proposition 2.4 (weak compactness of $\Pi_M(\mu, \nu)$).
- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: proof of Theorem 2.6 (compactness of $\Pi_M(\mu, \nu) \cup \bigcup_n \Pi_M(\mu_n, \nu)$ for $\mu_n \to \mu$ weakly with $\mu_n \preceq_C \nu$).
