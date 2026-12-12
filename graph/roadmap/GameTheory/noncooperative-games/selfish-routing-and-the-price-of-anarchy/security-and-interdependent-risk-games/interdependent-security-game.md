# Interdependent security game

In an *interdependent security* game, the strategic game on a finite set of players, each player $i$ decides whether to invest in protection, at a cost $c_i \ge 0$. A player $i$ that does not invest suffers a direct disaster with probability $p_i \in [0, 1]$, and one that invests none; independently of that and of one another, each other player $j$ that does not invest transmits a disaster to $i$ with probability $q_{ji} \in [0, 1]$, which affects $i$ whether or not it invested (the diagonal of $q$ plays no part). The loss $L_i \ge 0$ is non-additive: a disaster happens at most once, so $i$'s expected loss is $L_i$ times one minus the probability of no disaster,

$$
L_i \Bigl(1 - (1 - p_i)^{[\,i \text{ does not invest}\,]} \prod_{j \ne i,\ j \text{ does not invest}} (1 - q_{ji})\Bigr).
$$

Player $i$'s payoff is minus the sum of its investment cost, $c_i$ if it invests and $0$ otherwise, and its expected loss, so that each player minimizes expected loss plus investment cost.

## Remarks

Kunreuther and Heal's model (Journal of Risk and Uncertainty 26 (2003), Section 2, "A Model of Interdependent Security", "The 2-Agent Problem" and Table 1) has identical agents: each faces a loss $L$, the probability of a loss initiated on its own property is $p$ if it has not invested in security and zero if it has, and, whether or not it has invested, an agent may in addition suffer a loss by contagion from another agent that has not invested, with probability $q$ (with $n$ agents, $q/(n-1)$ from each other agent); damages are not additive, so a loss is suffered at most once. In the version presented at the NBER Insurance Project Workshop (1 February 2002), the contagion probability is $p$ times $q$. Here risks, costs and losses differ between players, and $q_{ji}$ is the probability that $j$ transmits a disaster to $i$. Baseline wealth is left out.

## Sources

- Howard Kunreuther and Geoffrey Heal, "Interdependent Security", Journal of Risk and Uncertainty 26 (2003), 231–249, Section 2 and Table 1.
- Howard Kunreuther and Geoffrey Heal, "Interdependent Security: The Case of Identical Agents", paper presented at the National Bureau of Economic Research Insurance Project Workshop, 1 February 2002, <https://users.nber.org/~confer/2002/insw02/kunreuther.pdf>, section "The 2-Agent Problem" and Table 1.
- Geoffrey Heal and Howard Kunreuther, "Modeling Interdependent Risks", Risk Analysis, 2007.
