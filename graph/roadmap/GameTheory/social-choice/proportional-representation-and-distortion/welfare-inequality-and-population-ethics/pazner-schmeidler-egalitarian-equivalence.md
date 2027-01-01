# Egalitarian-equivalent efficient allocations exist

Whenever the feasible set is compact and allows free disposal, there is a Pareto-efficient allocation in which every agent is indifferent between her bundle and one common reference bundle, even in production economies where efficient envy-free allocations may fail to exist.

**Setting.** There are $\ell\ge 1$ goods and $n\ge 1$ agents with complete, transitive, continuous and strictly monotone preferences $\succeq_i$ on $\mathbb{R}^\ell_{\ge 0}$. Feasible aggregate consumption vectors form a compact set $Z\subseteq\mathbb{R}^\ell_{\ge 0}$ that is comprehensive ($z\in Z$ and $0\le z'\le z$ imply $z'\in Z$) and contains some $\omega\in\mathbb{R}^\ell_{>0}$; $Z$ may arise from endowments together with a production technology. An allocation $(x_1,\dots,x_n)$ is feasible if $\sum_i x_i\in Z$.

**Definition.** A feasible allocation is egalitarian-equivalent if there is $r\in\mathbb{R}^\ell_{\ge 0}$ with

$$
x_i\sim_i r\quad\text{for every } i .
$$

**Theorem (Pazner and Schmeidler 1978).** There exists a Pareto-efficient egalitarian-equivalent allocation, with reference bundle $r=t^*\omega$ for some $t^*>0$.

**Conventions.** Strict monotonicity means $x\ge y$ and $x\neq y$ imply $x\succ_i y$. No convexity of preferences or of $Z$ is required for this existence result.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Let $t^*$ be the supremum of $t\ge 0$ for which some feasible allocation gives every agent a bundle at least as good as $t\omega$; it is positive (equal division of $\omega$ works for $t=1/n$), finite and attained by compactness and continuity.
- At $t^*$, scale down any bundle strictly preferred to $t^*\omega$ until indifference, using continuity, strict monotonicity and comprehensiveness, to obtain an egalitarian-equivalent allocation.
- If a feasible allocation Pareto-dominated it, transfer a little from an agent who strictly gains to all others to make everyone strictly better than $t^*\omega$, and by continuity better than $(t^*+\eta)\omega$, contradicting the definition of $t^*$.

## Sources

- Pazner, E. A., Schmeidler, D. (1978). [Egalitarian Equivalent Allocations: A New Concept of Economic Equity](https://doi.org/10.2307/1883182). The Quarterly Journal of Economics 92, 671.
