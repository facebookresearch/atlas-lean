# An active agent need not be the cheapest

There exists a total-effort reliability game with two agents in which an agent contributes positive effort at a pure Nash equilibrium even though the other agent has a strictly lower unit cost.

More precisely, there are positive real benefits $v_i$ and unit costs $c_i$ for $i\in\{1,2\}$ and a nondecreasing reliability function $P:\mathbb R\to[0,1]$ that is strictly concave and differentiable on $[0,\infty)$, with a right derivative at zero. Each agent $i$ chooses a real effort $x_i\ge 0$ to minimise

$$
v_i(1-P(x_1+x_2))+c_i x_i.
$$

For these data there is a profile $x$ at which neither agent can lower its cost by changing its effort alone, and there are agents $i,j$ with $x_i>0$ and $c_j<c_i$.

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §4.1 (Fact 3). For two agents, Varian notes that the agent with the higher unit cost can supply the effort if it has the higher benefit-cost ratio. The linked declaration proves this two-agent existence claim.
