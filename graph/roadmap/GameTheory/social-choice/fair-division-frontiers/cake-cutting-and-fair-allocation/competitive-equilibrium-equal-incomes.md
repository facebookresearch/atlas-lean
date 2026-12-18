# Competitive equilibrium from equal incomes

A competitive equilibrium from equal incomes divides a social endowment by giving every agent the same budget and posting prices at which each agent buys a most-preferred affordable bundle and all markets clear.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 1$ be a finite set of agents and let there be $m\ge 1$ divisible goods with aggregate endowment $\omega\in\mathbb{R}^m_{+}$, $\omega\ne 0$. Each agent $i$ has a complete and transitive preference $\succsim_i$ on $\mathbb{R}^m_{+}$. An allocation is a profile $x=(x_1,\dots,x_n)$ with $x_i\in\mathbb{R}^m_{+}$ and $\sum_{i\in N}x_i=\omega$.

**Definition (CEEI).** A price vector $p\in\mathbb{R}^m_{+}$ with $p\cdot\omega>0$ and an allocation $x$ form a competitive equilibrium from equal incomes if, with the common budget set

$$
B(p)=\left\{y\in\mathbb{R}^m_{+} : p\cdot y\le \tfrac{1}{n}\,p\cdot\omega\right\},
$$

every agent $i\in N$ satisfies

$$
x_i\in B(p)\quad\text{and}\quad x_i\succsim_i y\ \text{ for all } y\in B(p).
$$

The allocation $x$ is then a CEEI allocation.

**Conventions.**

- The condition $p\cdot\omega>0$ makes the common income $p\cdot\omega/n$ strictly positive; prices matter only up to a positive scalar, so one may normalize every income to $1$.
- Equivalently, $(x,p)$ is a Walrasian equilibrium of the exchange economy in which every agent owns the equal split $\omega/n$.
- Market clearing is with equality; under free disposal one requires $\sum_ix_i\le\omega$ and $p_k=0$ for every good $k$ in excess supply.
- For a measurable space the goods are measurable sets and the price is a measure; for indivisible goods exact CEEI can fail to exist and approximate versions are used.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. R. Varian, Equity, envy, and efficiency, Journal of Economic Theory 9 (1974), 63–91: [doi:10.1016/0022-0531(74)90075-1](https://doi.org/10.1016/0022-0531(74)90075-1).
- Related later work on competitive division with goods and bads: A. Bogomolnaia, H. Moulin, F. Sandomirskiy, E. Yanovskaya, Competitive Division of a Mixed Manna, Econometrica 85 (2017), 1847–1871: [doi:10.3982/ecta14564](https://doi.org/10.3982/ecta14564).
