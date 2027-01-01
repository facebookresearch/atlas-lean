# Reducing a strict value threshold to value minus infinity

**Lemma.** Let $\mathcal{G}$ be a [weighted timed game](weighted-timed-games.md) whose only target location is $\ell_t$ and whose final weights are all $0$, let $\ell_0$ be a location and let $\alpha$ be a non-negative integer. Let $\mathcal{G}'$ be the game obtained from $\mathcal{G}$ as follows:

- $\ell_t$ stays a location of Min but is no longer a target, and its location weight is $0$;
- an edge from $\ell_t$ to $\ell_0$ with no guard resets every clock and has weight $-\alpha$;
- a new target location $\ell'_t$ of Min with final weight $0$ is added, together with an edge from $\ell_t$ to $\ell'_t$ of weight $0$ with no guard and no reset.

Then, writing $\mathbf{0}$ for the valuation with all clocks equal to $0$,

$$
\mathrm{Val}_{\mathcal{G}'}(\ell_0, \mathbf{0}) = -\infty \quad\text{if and only if}\quad \mathrm{Val}_{\mathcal{G}}(\ell_0, \mathbf{0}) < \alpha .
$$

The right-hand side holds exactly when some strategy of Min has value below $\alpha$ from $(\ell_0, \mathbf{0})$ in $\mathcal{G}$, that is, when for some $\beta < \alpha$ every play the strategy allows reaches $\ell_t$ with weight at most $\beta$.

## Depends on

- [Weighted timed games](weighted-timed-games.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the game $\mathcal{G}'$ built from $\mathcal{G}$, a page showing that a strategy of Min with value below $\alpha$ in $\mathcal{G}$ gives plays of arbitrarily low weight in $\mathcal{G}'$, and a page showing that $\mathrm{Val}_{\mathcal{G}}(\ell_0, \mathbf{0}) \ge \alpha$ implies $\mathrm{Val}_{\mathcal{G}'}(\ell_0, \mathbf{0}) \ge \alpha$.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, *Optimal controller synthesis for timed systems*, *Logical Methods in Computer Science* 19(1):20, 2023, doi:10.46298/lmcs-19(1:20)2023, <https://lmcs.episciences.org/7419>; numbering of arXiv:2104.12577v5: the source supplies the base construction, in the proof of Proposition 3.12 (Section 3.1, p. 20:26), together with the values of strategies (Section 2.4, pp. 20:12–20:13) and the setting of games whose final weights are all $0$; the value form of the equivalence, the location weight $0$ of $\ell_t$ in $\mathcal{G}'$ and the absence of a guard on the edge to $\ell'_t$ are derived here.
