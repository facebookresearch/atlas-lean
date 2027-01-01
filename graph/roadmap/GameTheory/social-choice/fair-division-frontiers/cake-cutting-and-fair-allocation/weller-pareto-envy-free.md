# Weller's Pareto-optimal envy-free division

When finitely many nonatomic measures on a measurable space share the same null sets, some partition is simultaneously Pareto optimal and envy-free, and it is supported by a price measure as a competitive equilibrium from equal incomes.

**Setting.** Let $(C,\mathcal{F})$ be a measurable space and $n\ge 2$. Agent $i$ has a nonatomic probability measure $\mu_i$ on $\mathcal{F}$, and the $\mu_i$ are mutually absolutely continuous. A measurable partition $A=(A_1,\dots,A_n)$ of $C$ is

- envy-free if $\mu_i(A_i)\ge\mu_i(A_j)$ for all $i,j$;
- Pareto optimal if no measurable partition $B$ has $\mu_i(B_i)\ge\mu_i(A_i)$ for all $i$ with strict inequality for some $i$.

**Theorem (Weller 1985).** There is a measurable partition that is envy-free and Pareto optimal. It can be chosen together with a probability measure $p$ on $\mathcal{F}$, mutually absolutely continuous with the $\mu_i$, such that $p(A_i)=1/n$ and

$$
\mu_i(A_i)=\max\{\mu_i(B) : B\in\mathcal{F},\ p(B)\le 1/n\}\qquad\text{for every } i,
$$

so $(A,p)$ is a [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md) whose goods are the measurable sets.

## Expansion

- With $\nu=\frac1n\sum_j\mu_j$ and densities $f_i=d\mu_i/d\nu$, for weights $\lambda$ in the open simplex take partitions with $\lambda_if_i=\max_j\lambda_jf_j$ on $A_i$; they maximize $\sum_i\lambda_i\mu_i(A_i)$ and are Pareto optimal.
- A fixed-point argument on the simplex, using compactness and convexity of partition values (Dubins-Spanier), yields $\lambda$ and such a partition with $p(A_i)=1/n$, where $p$ has density proportional to $\max_j\lambda_jf_j$; weights cannot vanish because a zero weight would give agent $i$ a null piece.
- Since $\lambda_if_i$ is at most the density of $p$ (up to the normalizing constant) with equality on $A_i$, each $A_i$ maximizes $\mu_i$ on $\{p(B)\le 1/n\}$; every $A_j$ lies in this set, so the partition is envy-free.

## Depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Dubins-Spanier convexity of partition values](dubins-spanier-partition-convexity.md)
- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Sources

- W. A. Weller, Fair division of a measurable space, Journal of Mathematical Economics 14 (1985), 5–17: [doi:10.1016/0304-4068(85)90023-0](https://doi.org/10.1016/0304-4068(85)90023-0).
