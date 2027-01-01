# Competitive division of a mixed manna

When divisible items may be goods for some agents and bads for others, competitive divisions from equal incomes exist; for positive manna they maximize the product of utilities, and for negative manna they are the critical points of the product of disutilities on the efficient frontier.

**Setting.** Agents $N=\{1,\dots,n\}$, $n\ge 1$, and $m$ divisible items, one unit each; an allocation is $z=(z_i)$ with $z_i\in\mathbb{R}^m_{+}$ and $\sum_iz_i=\mathbf{1}$ (no disposal). Utility $u_i:\mathbb{R}^m_{+}\to\mathbb{R}$ is continuous, concave, homogeneous of degree one, and for each item either nondecreasing (a good for $i$) or nonincreasing (a bad for $i$). Let $\mathcal{U}$ be the set of feasible utility profiles. Let $N_+$ be the agents who can obtain strictly positive utility from some feasible allocation and $N_-=N\setminus N_+$. Let $\Gamma=\mathbb R_+^{N_+}\times\{0\}^{N_-}$. The manna is positive if a nonzero feasible profile gives all attracted agents strictly positive utility and all others zero; it is negative if $\mathcal U\cap\Gamma=\varnothing$, and null otherwise. A competitive division is an allocation $z$ with prices $p\in\mathbb{R}^m$ and common budget $\beta=1,-1,0$ for positive, negative, null manna, such that each $z_i$ maximizes $u_i$ on $\{y\in\mathbb{R}^m_{+}:p\cdot y\le\beta\}$ at minimal cost among maximizers. A profile $U$ with no zero coordinate is critical if $(1/|U_i|)_{i\in N}$ is a supporting normal of $\mathcal{U}$ at $U$.

**Theorem (Bogomolnaia, Moulin, Sandomirskiy and Yanovskaya 2017).**

1. A competitive division exists, and every competitive division is envy-free and Pareto efficient.
2. Positive manna: the competitive utility profile is unique and maximizes $\prod_{i\in N_+}U_i$ among feasible profiles with $U_i>0$ for $i\in N_+$ and $U_i=0$ for $i\in N_-$ .
3. Negative manna: the competitive utility profiles are exactly the critical points of $\prod_i|u_i|$ among efficient profiles in $\mathbb{R}^N_{--}$; there may be several.
4. Null manna: the competitive utility profile is $0$.

## Expansion

- For a candidate efficient profile, use supporting prices from the concave program and verify the budget condition with homogeneity, via Euler's identity $u_i(z_i)=\nabla u_i(z_i)\cdot z_i$ where differentiable.
- Positive case: first-order conditions of maximizing $\sum_{i\in N_+}\log U_i$ over the convex set of all profiles $U$ with $U_i=0$ for $i\in N_-$ that lie weakly below a feasible one are the competitive conditions with budget $1$ (Eisenberg-Gale). The zero coordinates have to be imposed: for one unit each of two items, $u_1=x-y/2$ and $u_2=-y$, maximizing $U_1$ alone would select $(1,-1)$. The set $\mathcal{U}$ itself need not be convex; its downward closure is, because the $u_i$ are concave.
- Negative case: competitive profiles correspond to points where the normal $(1/|U_i|)$ supports $\mathcal{U}$; existence follows from a fixed-point argument on the negative efficient frontier.

## Depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Proof depends on

- [Competitive equilibrium from equal incomes](competitive-equilibrium-equal-incomes.md)

## Sources

- A. Bogomolnaia, H. Moulin, F. Sandomirskiy, E. Yanovskaya, Competitive Division of a Mixed Manna, Econometrica 85 (2017), 1847–1871: [doi:10.3982/ecta14564](https://doi.org/10.3982/ecta14564).
