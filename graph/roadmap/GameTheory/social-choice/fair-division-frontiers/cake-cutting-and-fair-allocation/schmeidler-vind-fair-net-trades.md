# Schmeidler-Vind fair net trades

Competitive allocations have fair net trades: no agent prefers what another agent's net trade would give him; in large smooth economies the converse holds for efficient allocations, tying fairness of trades to competition.

**Setting.** An exchange economy with $n\ge 2$ agents, $m\ge 1$ goods, endowments $\omega_i\in\mathbb{R}^m_{+}$ and preferences $\succsim_i$ on $\mathbb{R}^m_{+}$. An allocation $x$ with $\sum_ix_i=\sum_i\omega_i$ has net trades $z_i=x_i-\omega_i$, and has fair net trades if for all $i,j$

$$
\omega_i+z_j\in\mathbb{R}^m_{+}\ \Longrightarrow\ x_i\succsim_i\omega_i+z_j.
$$

**Theorem (Schmeidler and Vind 1972).**

1. If $(x,p)$ is a competitive equilibrium, each $x_i$ being $\succsim_i$-best on $\{y\in\mathbb{R}^m_{+}:p\cdot y\le p\cdot\omega_i\}$, then $x$ has fair net trades.
2. (Large smooth economies.) Let types $t$ range over an open connected $T\subseteq\mathbb{R}^d$ with a probability measure charging every nonempty open set; let type $t$ have endowment $\omega(t)$ and a strictly quasi-concave $C^1$ utility $u(\cdot,t)$ with positive gradient; let $x(t)$ be interior with $C^1$ net trades $z(t)=x(t)-\omega(t)$, $\int z=0$, efficient with supporting prices $p\gg0$. If no type prefers $\omega(t)+z(s)$ to $x(t)$, then $p\cdot z(t)=0$ for all $t$ and $(x,p)$ is a competitive equilibrium.

**Conventions.** Part 2 is the smooth continuum form of the large-economy converse; efficiency is needed, since the no-trade allocation always has fair net trades.

## Expansion

- Part 1: $p\cdot z_j\le 0$ in equilibrium, so $\omega_i+z_j$ is affordable for $i$ and cannot be strictly preferred to $x_i$.
- Part 2: $s=t$ maximizes $s\mapsto u(\omega(t)+z(s),t)$, so $p\cdot Dz(t)=0$ and $p\cdot z$ is constant on connected $T$; $\int z=0$ makes the constant zero.
- Each $x(t)$ then lies on its budget line with gradient proportional to $p$, and strict quasi-concavity makes it the demanded bundle.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Schmeidler, K. Vind, Fair Net Trades, Econometrica 40 (1972), 637–642: [doi:10.2307/1912958](https://doi.org/10.2307/1912958).
- Related discussion of fairness and competition: H. R. Varian, Equity, envy, and efficiency, Journal of Economic Theory 9 (1974), 63–91: [doi:10.1016/0022-0531(74)90075-1](https://doi.org/10.1016/0022-0531(74)90075-1).
