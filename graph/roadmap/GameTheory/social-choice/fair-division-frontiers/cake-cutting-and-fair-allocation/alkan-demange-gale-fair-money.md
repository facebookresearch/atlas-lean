# Alkan-Demange-Gale fair allocation with money

When indivisible objects are allocated together with a fixed amount of money and utilities are continuous, strictly increasing in money, and such that enough money compensates for any difference between objects, envy-free allocations exist for every amount of money and every envy-free allocation is Pareto efficient.

**Setting.** A set $N$ of $n\ge 1$ agents, a set $A$ of $n$ indivisible objects, and a total amount of money $M\in\mathbb{R}$ (negative $M$ is a rent to collect). Agent $i$ has utility $u_i(a,m)$ for object $a$ with money $m\in\mathbb{R}$, where each $m\mapsto u_i(a,m)$ is continuous and strictly increasing, and money compensates for objects: for all $a,b\in A$ and $m\in\mathbb{R}$ there are $m',m''$ with $u_i(a,m')<u_i(b,m)<u_i(a,m'')$. An allocation is a bijection $\sigma:N\to A$ with transfers $(m_i)$, $\sum_im_i=M$; it is fair if

$$
u_i(\sigma(i),m_i)\ge u_i(\sigma(j),m_j)\qquad\text{for all } i,j\in N.
$$

**Theorem (Alkan, Demange and Gale 1991).**

1. For every $M\in\mathbb{R}$ a fair allocation exists.
2. Every fair allocation is Pareto efficient among allocations with total money $M$.

In the quasi-linear case $u_i(a,m)=v_i(a)+m$ this specializes to: every fair allocation uses an assignment maximizing $\sum_iv_i(\sigma(i))$, and the fair price vectors $p$ (with $m_i=-p_{\sigma(i)}$ and $\sum_ap_a=-M$) form a nonempty convex polytope, each making every welfare-maximizing assignment fair.

## Expansion

- Efficiency: if $(\tau,m')$ Pareto dominates a fair $(\sigma,m)$, let $j(i)=\sigma^{-1}(\tau(i))$; then $u_i(\tau(i),m'_i)\ge u_i(\sigma(i),m_i)\ge u_i(\tau(i),m_{j(i)})$, so $m'_i\ge m_{j(i)}$, strictly for some $i$, and summing over the bijection contradicts $\sum_im'_i=M$.
- Quasi-linear existence: take a welfare-maximizing assignment with dual prices of the assignment linear program and shift all prices by a constant to sum to $-M$.
- General existence: a fixed-point or Sperner-type argument over price vectors with fixed sum, with the compensation condition keeping prices bounded and continuity closing the argument.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Alkan, G. Demange, D. Gale, Fair Allocation of Indivisible Goods and Criteria of Justice, Econometrica 59 (1991), 1023–1039: [doi:10.2307/2938172](https://doi.org/10.2307/2938172).
