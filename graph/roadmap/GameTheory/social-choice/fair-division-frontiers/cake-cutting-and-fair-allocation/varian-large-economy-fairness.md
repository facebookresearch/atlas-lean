# Varian's fairness in large economies

In a large exchange economy with smooth preferences and a connected continuum of agent types, a smooth allocation that is Pareto efficient and envy-free gives every agent the same income at the supporting prices, so it is a competitive equilibrium from equal incomes.

**Setting.** Agent types $t$ range over an open connected set $T\subseteq\mathbb{R}^d$, $d\ge 1$, carrying a probability measure $\tau$ with $\tau(U)>0$ for every nonempty open $U\subseteq T$. Type $t$ has utility $u(\cdot,t):\mathbb{R}^m_{++}\to\mathbb{R}$, continuously differentiable with $\nabla_xu(x,t)\in\mathbb{R}^m_{++}$ and strictly quasi-concave. An allocation is a continuously differentiable map $x:T\to\mathbb{R}^m_{++}$ with $\int_Tx\,d\tau=\bar\omega$, the aggregate endowment. It is envy-free if $u(x(t),t)\ge u(x(s),t)$ for all $s,t\in T$, and efficient with supporting prices $p\in\mathbb{R}^m_{++}$ if $\nabla_xu(x(t),t)=\theta(t)\,p$ with $\theta(t)>0$ for every $t$.

**Theorem (Varian 1976).** If $x$ is envy-free and efficient with supporting prices $p$, then

$$
p\cdot x(t)=p\cdot\bar\omega\qquad\text{for every } t\in T,
$$

and each $x(t)$ maximizes $u(\cdot,t)$ on $\{y\in\mathbb{R}^m_{++}:p\cdot y\le p\cdot\bar\omega\}$; thus $(x,p)$ is a competitive equilibrium from equal incomes.

## Expansion

- Envy-freeness says $s=t$ maximizes $s\mapsto u(x(s),t)$, so the first-order condition gives $\nabla_xu(x(t),t)\cdot D x(t)=0$.
- By efficiency this becomes $p\cdot Dx(t)=0$, so $t\mapsto p\cdot x(t)$ is locally constant, hence constant on the connected set $T$; integrating gives the constant $p\cdot\bar\omega$.
- Each $x(t)$ lies on the budget line with gradient proportional to $p$; strict quasi-concavity makes this tangency a utility maximum on the budget set, as in [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md).

## Depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Sources

- H. R. Varian, Two problems in the theory of fairness, Journal of Public Economics 5 (1976), 249–260: [doi:10.1016/0047-2727(76)90018-9](https://doi.org/10.1016/0047-2727(76)90018-9).
