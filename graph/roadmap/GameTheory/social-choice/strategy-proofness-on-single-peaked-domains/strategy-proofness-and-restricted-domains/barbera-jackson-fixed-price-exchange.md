# Barbera-Jackson strategy-proof exchange

In a two-good exchange economy with two agents, the strategy-proof and individually rational mechanisms are exactly those in which the agents trade in proportions fixed in advance, one for each direction of trade. For more agents, trade in a finite number of fixed proportions characterizes strategy-proof mechanisms under nonbossiness, a version of anonymity and further conditions. Such mechanisms are generally inefficient. The quantities on offer at a fixed proportion can be limited, down to a single trade that both agents take or leave, and fixing the prices of several rounds of trade in advance does not by itself give strategy-proofness.

**Setting.** There are $n\ge 2$ agents and two goods; agent $i$ owns $\omega_i\in\mathbb R_{++}^2$. Preferences are continuous, strictly monotone and strictly convex on $\mathbb R_+^2$. A mechanism $f$ assigns feasible allocations, $\sum_i f_i(R)=\sum_i\omega_i$. It is *individually rational* if $f_i(R)\,R_i\,\omega_i$; *anonymous* if permuting preferences of agents with equal endowments permutes their bundles; and *nonbossy* if whenever

$$
f_i(R'_i,R_{-i})=f_i(R)\quad\text{then}\quad f(R'_i,R_{-i})=f(R).
$$

**Theorem (Barberà-Jackson 1995, two agents).** Let $n=2$, let $e=(\omega_1,\omega_2)$ and let $D$ be the set of all allocations $f(R)$. Then $f$ is strategy-proof and individually rational if and only if it is a *fixed-proportion trading* mechanism: $D$ is closed and contains $e$, and there are an agent $i$ and prices $p\ge q>0$ of the first good in units of the second such that

- in every allocation in $D$ other than $e$, agent $i$ either buys the first good at price $p$ or sells it at price $q$;
- agent $i$ selects a best allocation $a$ in $D$, and $f(R)$ is a best allocation for the other agent among those in $D$ on the segment from $e$ to $a$. In both choices ties are broken by a rule that responds to the preference of the other agent only in that agent's favor.

If $\omega_1=\omega_2$ and $f$ is anonymous, one price $p=q$ suffices, because exchanging the two bundles of an allocation in $D$ gives an allocation in $D$.

**More agents.** For $n\ge3$ the characterization in the source assumes nonbossiness, a version of anonymity and further technical conditions. The strategy-proof mechanisms are then those obtained from trading in a finite number of proportions fixed in advance. The number of proportions that can be accommodated is proportional to the number of agents, and the mechanisms stay inefficient as the economy grows. One mechanism with all four properties of the setting, for every $n$, is trade at a single fixed price: each agent states the quantity to buy or sell at this price, the short side is served in full, and the long side is rationed by the uniform rule. The four properties alone do not force this form, as the first of the next two examples shows.

**Limited quantities.** Let two agents own $(1,1)$ each, and let the mechanism carry out the swap that gives $(2,0)$ to one agent and $(0,2)$ to the other, in either orientation, if both agents strictly prefer it to no trade. Since $(1,1)$ is the midpoint of $(2,0)$ and $(0,2)$, no strictly convex preference ranks both of them above $(1,1)$, so at most one orientation is possible. Given the report of the other agent, each agent has at most one offer and can decline it. So the mechanism is strategy-proof and individually rational, and it is anonymous and nonbossy. With utilities $(1+x)^2(1+y)$ and $(1+x)(1+y)^2$ the swap takes place, since $9>8$ for both, although at price $1$ each agent would trade only $\tfrac23$. No sequence of rounds of voluntary trade with all quantities on offer ends there: in a last round the buyer of the first good would need a price of at most $\tfrac23$ and the seller a price of at least $\tfrac32$.

**Several rounds.** Rounds of trade at prices fixed in advance need not be strategy-proof. Let two agents own $(1,1)$ each, with utilities $(1+x)^2(1+y)$ for $A$ and $(1+x)(1+y)^4$ for $B$, and let them trade $x$ against $y$ at price $1$ and then at price $\tfrac12$, the smaller offer being served. If both are truthful, $A$ buys $\tfrac23$ in the first round and nothing in the second, and ends with $(\tfrac53,\tfrac13)$. If $A$ reports $(1+x)(1+y)$, nothing is traded in the first round and $A$ buys $\tfrac45$ in the second, ending with $(\tfrac95,\tfrac35)$, which is more of both goods.

## Expansion

- Show that by strategy-proofness the bundle of an agent is a best one, for the reported preference, in the set of bundles that this agent can attain given the other reports. Individual rationality compares it with the endowment, which need not itself be attainable. For two agents it always is: for every preference of one agent the other has a preference for which only $e$ is individually rational for both. For more agents, add to the swap above a third agent who owns $(2,2)$, let the two roles get $(2,0)$ and $(0,1.9)$, and give the remaining $0.1$ of the second good to the third agent, who has no say. With the same two utilities the swap still takes place, since $9>8$ and $8.41>8$, and the third agent then cannot attain $(2,2)$.
- For two agents, use that all strictly convex preferences are admitted to show that the allocations in $D$ in which a given agent buys the first good lie on one line through $e$, and likewise those in which this agent sells it.
- Check conversely that fixed-proportion trading between two agents is strategy-proof and individually rational. Let $a\ne e$. Since $p\ge q$, agent $i$ prefers $e$ to every trade in the direction opposite to that of $a$: if such a trade were at least as good as $e$, then the mixture of it with $a$ in which the first good cancels would be better than $e$ by strict convexity, but it leaves at most the endowment. Of two allocations in $D$ on the segment from $e$ to $a$, agent $i$ finds the one nearer to $a$ at least as good: either it is $a$, a best choice in $D$, or it is a strict convex combination of $a$ and the farther one. For quantities that are not in $D$ this can fail: in the swap above the buyer's best choice in $D$ has utility $9$, but two thirds of this trade would give $\frac{256}{27}>9$.
- For $n\ge3$, use nonbossiness, anonymity and the further conditions of the source to show that option sets are generated by a finite number of trading proportions that are fixed independently of preferences.
- Where all quantities are on offer at a fixed price, the quantities that an agent may want are ranked by a single-peaked preference, and rationing the long side is a division problem as for the uniform rule. Fixing the order, the prices and the rationing of several rounds in advance does not by itself give strategy-proofness, as the second example shows.

## Depends on

None.

## Proof depends on

- [Uniform rule for the division problem](uniform-rule-division-problem.md)

## Sources

- [Barberà and Jackson (1995), Strategy-proof exchange, Econometrica 63, 51-87](https://doi.org/10.2307/2951697)
- Barberà (2010), Strategy-proof social choice, Barcelona Economics Working Paper 420, Section 9.2.2, Definition 7 and Theorem 12, for two agents, and Section 9.2.3 for three or more. The statements above follow this survey and the abstract of the original paper.
