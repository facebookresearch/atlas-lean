# Almost-divergent weighted timed games

Let $G$ be a bounded [weighted timed game](../weighted-timed-games.md) with integer guard constants. In its region abstraction at granularity one, each state records a location and a clock region. For the common clock bound $M$, valuations in $[0,M)$ in each clock are grouped by their integer parts, which fractional parts are zero, and the weak order of their fractional parts. A finite play follows a region path when it visits the indicated location-region pairs, taking the indicated edges from the indicated regions after each delay. A region cycle is a nonempty such path returning to its initial region state; its concrete endpoint valuations need not agree.

The game is *almost-divergent* when both conditions hold for every region cycle $p$ and every finite play $\rho$ following it. Write $w(\rho)$ for the sum of the delay and discrete edge weights, without a final weight.

1. $w(\rho)\leq -1$, $w(\rho)=0$, or $w(\rho)\geq 1$.
2. If $w(\rho)=0$, take any decomposition $p=p_1p_2p_3$ at two occurrences of the same region state, where $p_2$ and $p_3p_1$ are both shorter nonempty cycles. Every play following $p_2$ and every play following $p_3p_1$ must have weight zero.

## Depends on

- [Weighted timed games](../weighted-timed-games.md)
- [Clock regions of timed automata](../../../../../Logic/temporal-logic/timed-and-infinite-state-verification/clock-regions-of-timed-automata.md)

## Proof depends on

None.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, [“Optimal controller synthesis for timed systems”](https://arxiv.org/pdf/2104.12577v5), *Logical Methods in Computer Science* 19(1):20 (2023), Definition 2.1 (bounded clock regions), §2.6, Definitions 2.11–2.12 (region paths and the region game), and Definition 3.6 with the preceding cycle decomposition, pp. 20:22–20:23.
