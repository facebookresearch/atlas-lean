# Hurwicz's impossibility theorem for strategy-proof exchange

Consider an exchange economy with $n=2$ agents and $\ell=2$ goods. Agent $i\in\{1,2\}$ has an endowment $\omega^i\in\mathbb{R}^2_{++}$, and $\omega=\omega^1+\omega^2$. The set of feasible allocations is

$$Z=\{(z^1,z^2)\in\mathbb{R}^2_+\times\mathbb{R}^2_+ : z^1+z^2=\omega\}.$$

Let $\mathcal{C}$ be the set of classical preferences on $\mathbb{R}^2_+$: orderings that are continuous, strictly monotone (if $x\ge y$ componentwise and $x\ne y$, then $x$ is strictly preferred to $y$) and strictly convex. An allocation rule is a map $\phi\colon\mathcal{C}\times\mathcal{C}\to Z$, written $\phi(R)=(\phi^1(R),\phi^2(R))$. Consider the properties:

- *Strategy-proofness*: for each agent $i$, all $R\in\mathcal{C}\times\mathcal{C}$ and all $R_i'\in\mathcal{C}$, $\phi^i(R)\,R_i\,\phi^i(R_i',R_{-i})$.
- *Pareto efficiency*: for every $R$, no feasible allocation $z\in Z$ satisfies $z^i\,R_i\,\phi^i(R)$ for both agents with strict preference for at least one.
- *Individual rationality*: for every $R$ and each agent $i$, $\phi^i(R)\,R_i\,\omega^i$.

Then no allocation rule is simultaneously strategy-proof, Pareto efficient and individually rational.

## Remarks

Serizawa (2002, abstract) states Hurwicz's theorem for two agents and two goods when the domain includes a sufficiently wide class of classical preferences, and extends it to pure exchange economies with any finite numbers $n\ge 2$ of agents and $\ell\ge 2$ of goods, on the class of classical, homothetic and smooth preferences.

## Expansion

Write an allocation as agent 1's bundle $x$, agent 2 receiving $\omega-x$. Suppose $\phi$ has the three properties.

1. *Monotonic transformations preserve the outcome.* Call $R_i^{\circ}$ a strict monotonic transformation of $R_i$ at a bundle $c$ if every bundle $c'\ne c$ with $c\,R_i\,c'$ satisfies $c\,P_i^{\circ}\,c'$. If $R_i^{\circ}$ is such a transformation at $\phi^i(R)$, then $\phi(R_i^{\circ},R_{-i})=\phi(R)$: strategy-proofness at $R$ gives $\phi^i(R)\,R_i\,\phi^i(R_i^{\circ},R_{-i})$, so the two bundles are equal or $\phi^i(R)\,P_i^{\circ}\,\phi^i(R_i^{\circ},R_{-i})$, and the latter contradicts strategy-proofness at $(R_i^{\circ},R_{-i})$; with two agents, feasibility then fixes the other bundle.
2. *Starting profile.* Choose Cobb–Douglas preferences $R_1,R_2$ whose marginal rates of substitution differ at the endowment, so that the endowment allocation is not efficient and every efficient, individually rational allocation lies in the interior of the box. Let $x=\phi^1(R)$, so $x\gg 0$ and $c^{\ast}=\omega-x\gg 0$.
3. *Someone gains strictly from trade.* If both agents were indifferent between $\phi(R)$ and their endowments, then $x\ne\omega^1$, and by strict convexity the midpoint of the two allocations would make both agents strictly better off, contradicting efficiency. By symmetry assume $c^{\ast}\,P_2\,\omega^2$.
4. *Kinked transformation for agent 2.* For $\varepsilon>0$ let $R_2^{\circ}$ be represented by $\min\{c_1/c^{\ast}_1,\,c_2/c^{\ast}_2\}+\varepsilon\big(2-e^{-c_1}-e^{-c_2}\big)$. It is classical, and its indifference curves are kinked along the ray through $c^{\ast}$: as $\varepsilon\to 0$, the normal cone at each kink contains every slope in any fixed compact interval of positive slopes, while off the ray every marginal rate of substitution tends to $0$ or $\infty$. Because the added term is bounded and $R_2$'s indifference curve through $c^{\ast}$ is locally Lipschitz, $R_2^{\circ}$ is a strict monotonic transformation of $R_2$ at $c^{\ast}$ for small $\varepsilon$. By step 1, $\phi(R_1,R_2^{\circ})=\phi(R)$, and $c^{\ast}\,P_2^{\circ}\,\omega^2$.
5. *Agent 1's misreport.* Since $x$ and $\omega^1$ are both individually rational and efficient trade is nontrivial, $x-\omega^1$ has one positive and one negative coordinate, so some Cobb–Douglas preference $R_1'$ has $\omega^1\,P_1'\,x$. On the reported individually rational set $\{z : z\,R_1'\,\omega^1\}$ within the box, $R_1'$ has marginal rates of substitution in a compact interval of positive numbers. For small $\varepsilon$, the allocations that are efficient for $(R_1',R_2^{\circ})$ and individually rational for $R_1'$ therefore lie on the ray: $z(s)=\omega-s\,c^{\ast}=x+(1-s)c^{\ast}$.
6. *Contradiction.* On the ray, agent 2's individual rationality under $R_2^{\circ}$ requires $s\ge s_0$ for some $s_0<1$, and agent 1's reported individual rationality requires $s\le s_U$, where $s_U<1$ because $x=z(1)$ violates it. So $\phi^1(R_1',R_2^{\circ})=z(s)$ with $s<1$, hence $z(s)\gg x$ and $z(s)\,P_1\,x$ by strict monotonicity. Agent 1 with true preference $R_1$ gains by reporting $R_1'$ at $(R_1,R_2^{\circ})$, contradicting strategy-proofness. The case $x\,P_1\,\omega^1$ is symmetric, with the roles of the agents exchanged.

## Depends on

- [Pure exchange economy](../../../../Economics/general-equilibrium/first-welfare-theorem/exchange-economy.md)

## Sources

- Leonid Hurwicz, *On Informationally Decentralized Systems*, in C. B. McGuire and R. Radner (eds.), *Decision and Organization*, North-Holland, Amsterdam, 1972, pp. 297–336, for the theorem (not read; unverified).
- [Shigehiro Serizawa, *Inefficiency of Strategy-Proof Rules for Pure Exchange Economies*, *Journal of Economic Theory* 106(2):219–241, 2002](https://doi.org/10.1006/jeth.2002.2940), abstract, for the statement of Hurwicz's theorem and the extension to $n\ge 2$ agents and $\ell\ge 2$ goods (full text not read; unverified).
