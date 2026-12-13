# Roberts's weighted utilitarianism theorem

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$ and strict parts $P_u$. If $F$ satisfies independence of irrelevant alternatives, weak Pareto, continuity and invariance under cardinal unit comparability, then there is a nonzero vector $\lambda\in\mathbb{R}^N$ with $\lambda_i\ge 0$ for all $i\in N$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

$$\sum_{i\in N}\lambda_i u_i(x)>\sum_{i\in N}\lambda_i u_i(y)\implies x\,P_u\,y.$$

## Expansion

1. Apply [Roberts's weak neutrality lemma](roberts-weak-neutrality-lemma.md) to obtain the continuous weakly Paretian ordering $R^{\ast}$ on $\mathbb{R}^N$ whose strict part $P^{\ast}$ is induced by $F$: $v\,P^{\ast}\,w$ iff $x\,P_u\,y$ for distinct $x,y$ and $u\in\mathcal{U}$ with $u(x)=v$ and $u(y)=w$.
2. Because $P^{\ast}$ is induced by $F$, invariance of $F$ under cardinal unit comparability transfers directly to $P^{\ast}$: $v\,P^{\ast}\,w\iff (v-w)\,P^{\ast}\,0$, and $P^{\ast}$ is invariant under positive scaling. Hence $C=\{d\in\mathbb{R}^N : d\,P^{\ast}\,0\}$ is a nonempty open convex cone containing $\mathbb{R}^N_{++}$ (by weak Pareto of $R^{\ast}$) and excluding $0$.
3. Apply Hahn–Banach separation to separate the open convex cone $C$ from $\{0\}$ to obtain a nonzero vector $\lambda\in\mathbb{R}^N$ with $\lambda\cdot d>0$ for all $d\in C$; since $\mathbb{R}^N_{++}\subseteq C$, $\lambda_i\ge 0$ for all $i$, and continuity with completeness of $R^{\ast}$ shows $\lambda\cdot d>0\implies d\in C$.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)

## Proof depends on

- [Roberts's weak neutrality lemma](roberts-weak-neutrality-lemma.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Kevin W. S. Roberts, "Interpersonal Comparability and Social Choice Theory", *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002), the weighted-utilitarian characterization under cardinal unit comparability.
