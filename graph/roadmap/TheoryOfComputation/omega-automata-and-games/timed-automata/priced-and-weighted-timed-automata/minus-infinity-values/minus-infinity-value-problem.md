# The minus-infinity value problem

The input is a [weighted timed game](../weighted-timed-games.md) $G$ and one of its locations $\ell_0$. With $\mathbf 0$ the valuation assigning zero to every clock, the answer is yes exactly when $\operatorname{Val}_G(\ell_0,\mathbf 0)=-\infty$.

Here the value is the infimum over Min's strategies of the supremum over Max's strategies of the payoff from that configuration. A play that reaches a target pays its accumulated delay and edge weights plus the target's final weight; a play that never reaches a target pays $+\infty$.

## Depends on

- [Weighted timed games](../weighted-timed-games.md)

## Proof depends on

None.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, [“Optimal controller synthesis for timed systems”](https://arxiv.org/pdf/2104.12577v5), *Logical Methods in Computer Science* 19(1):20 (2023), §2.4, pp. 20:12–20:15 (play weights, strategy values and the minus-infinity value problem).
