# Hurwicz's Impossibility Theorem for Strategy-Proof Exchange

In a two-agent, two-good exchange economy with classical preferences, no allocation rule is at once strategy-proof, Pareto efficient and individually rational.

## Statement

Consider an exchange economy with two agents and two goods. Agent $i\in\{1,2\}$ has an endowment $\omega^i\in\mathbb{R}^2_{++}$, and $\omega=\omega^1+\omega^2$. The set of feasible allocations is

$$Z=\{(z^1,z^2)\in\mathbb{R}^2_+\times\mathbb{R}^2_+ : z^1+z^2=\omega\}.$$

Let $\mathcal{C}$ be the set of classical preferences on $\mathbb{R}^2_+$: orderings that are continuous, strictly monotone (if $x\ge y$ componentwise and $x\ne y$, then $x$ is strictly preferred to $y$) and strictly convex. An allocation rule is a map $\phi\colon\mathcal{C}\times\mathcal{C}\to Z$, written $\phi(R)=(\phi^1(R),\phi^2(R))$. Consider the properties:

- *Strategy-proofness*: for each agent $i$, all $R\in\mathcal{C}\times\mathcal{C}$ and all $R_i'\in\mathcal{C}$, $\phi^i(R)\,R_i\,\phi^i(R_i',R_{-i})$.
- *Pareto efficiency*: for every $R$, no feasible allocation $z\in Z$ satisfies $z^i\,R_i\,\phi^i(R)$ for both agents with strict preference for at least one.
- *Individual rationality*: for every $R$ and each agent $i$, $\phi^i(R)\,R_i\,\omega^i$.

Then no allocation rule is simultaneously strategy-proof, Pareto efficient and individually rational. The conclusion persists on any larger domain of preferences containing $\mathcal{C}$, since restricting such a rule to $\mathcal{C}\times\mathcal{C}$ preserves all three properties.

Thus the competitive allocations and every other efficient and voluntary trading outcome in an Edgeworth box can be manipulated by misrepresenting preferences; this result launched the study of incentive compatibility in resource allocation.

## Expansion

1. For a profile $R$, efficiency and individual rationality place $\phi(R)$ on the contract curve inside the lens of allocations both agents weakly prefer to the endowment, the core of the Edgeworth box.
2. Choose a profile at which the core is a nondegenerate arc and consider the position of $\phi(R)$ on it.
3. If $\phi(R)$ is not agent 1's most preferred core allocation, construct a classical report $R_1'$ whose indifference curve through $\omega^1$ cuts the true core so that every efficient and individually rational allocation at $(R_1',R_2)$ is strictly better for agent 1 under $R_1$ than $\phi(R)$; strategy-proofness then fails for agent 1.
4. Symmetrically, if $\phi(R)$ is not agent 2's most preferred core allocation, agent 2 has a profitable misreport.
5. Since the two endpoints of a nondegenerate core arc differ, no allocation can be both agents' most preferred core allocation, a contradiction. Zhou's and Serizawa's treatments give the details for pure exchange economies; Serizawa (1996) extends the impossibility to public-good economies.

## Depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)
- [Pure exchange economy](../../../../Economics/general-equilibrium/first-welfare-theorem/exchange-economy.md)

## Proof depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Sources

- Leonid Hurwicz, "On Informationally Decentralized Systems", in C. B. McGuire and R. Radner (eds.), *Decision and Organization*, North-Holland, 1972.
- Lin Zhou, "Inefficiency of strategy-proof allocation mechanisms in pure exchange economies", *Social Choice and Welfare* 8(3):247–254, 1991, [doi:10.1007/bf00177662](https://doi.org/10.1007/bf00177662).
- Shigehiro Serizawa, "Inefficiency of Strategy-Proof Rules for Pure Exchange Economies", *Journal of Economic Theory* 106(2):219–241, 2002, [doi:10.1006/jeth.2002.2940](https://doi.org/10.1006/jeth.2002.2940).
- Shigehiro Serizawa, "Strategy-proof and individually rational social choice functions for public good economies", *Economic Theory* 7(3):501–512, 1996, [doi:10.1007/bf01213663](https://doi.org/10.1007/bf01213663).
- Salvador Barberà, "An introduction to strategy-proof social choice functions", *Social Choice and Welfare* 18(4):619–653, 2001, [doi:10.1007/s003550100151](https://doi.org/10.1007/s003550100151).
