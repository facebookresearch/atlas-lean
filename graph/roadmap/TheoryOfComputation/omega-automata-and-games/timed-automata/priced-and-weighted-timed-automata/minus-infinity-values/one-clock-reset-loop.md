# A one-clock reset loop of value minus infinity

In the one-clock weighted timed game $G$ of Busatto-Gaston, Monmege and Reynier's Figure 6, Min owns location $\ell_5$, with weight rate $-2$. Its self-loop has guard $1<x<3$, resets clock $x$ and has discrete weight $1$. Its only other outgoing edge has guard $x<3$ and discrete weight $0$, and leads to the target $\ell_3$, whose final weight is identically zero.

For every initial valuation $\nu$ with $0\leq\nu(x)<3$, the value $\operatorname{Val}_G(\ell_5,\nu)$ is $-\infty$.

## Depends on

- [Weighted timed games](../weighted-timed-games.md)

## Proof depends on

None beyond the game and payoff specified above.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, [“Optimal controller synthesis for timed systems”](https://arxiv.org/pdf/2104.12577v5), *Logical Methods in Computer Science* 19(1):20 (2023), §2.4, Figure 6 and Example 2.10, p. 20:14 (the value at $\ell_5$).
