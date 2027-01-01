# Leximin social welfare ordering

The leximin ordering ranks utility vectors by first comparing the worst-off positions, then the second worst-off, and so on; it is the lexicographic refinement of the Rawlsian maximin criterion.

**Setting.** Fix $n\ge 1$. For $u\in\mathbb{R}^n$ let $u_{(1)}\le u_{(2)}\le\dots\le u_{(n)}$ be its components in nondecreasing order.

**Definition (leximin).** The library has this order as `LeximinLE` in `MathlibExt.GameTheory.SocialChoice.PanelSelection`, for real functions on any finite set: `LeximinLE v u` is $u\succeq_L v$ below. In components, for $u,v\in\mathbb{R}^n$, $u\sim_L v$ if $u_{(k)}=v_{(k)}$ for all $k$, and $u\succ_L v$ if there is $k\in\{1,\dots,n\}$ with

$$
u_{(j)}=v_{(j)}\ \text{ for all } j<k\quad\text{and}\quad u_{(k)}>v_{(k)}.
$$

Then $u\succeq_L v$ means $u\succ_L v$ or $u\sim_L v$.

**Basic facts.** $\succeq_L$ is a complete preorder on $\mathbb{R}^n$; it is anonymous (invariant under permuting coordinates), satisfies strong Pareto, and is invariant under applying one strictly increasing map $\varphi:\mathbb{R}\to\mathbb{R}$ to all coordinates. For $n\ge 2$ it is not continuous and admits no real-valued representation. The leximax ordering is defined in the same way using the nonincreasing rearrangement. For $n=1$ leximin is the usual order of $\mathbb{R}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hammond, P. J. (1976). [Equity, Arrow's Conditions, and Rawls' Difference Principle](https://doi.org/10.2307/1913445). Econometrica 44, 793.
- Deschamps, R., Gevers, L. (1978). [Leximin and utilitarian rules: A joint characterization](https://doi.org/10.1016/0022-0531(78)90068-6). Journal of Economic Theory 17, 143-163.
