# d'Aspremont–Gevers and Roberts Welfarism Theorems

How much interpersonal comparability a social welfare functional uses determines its form: unit comparability leads to utilitarian rules and level comparability leads to leximin.

## Statement

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$.

1. **Welfarism.** If $F$ satisfies independence of irrelevant alternatives and Pareto indifference, then there is an ordering $R^{\ast}$ of $\mathbb{R}^N$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

    $$x\,R_u\,y\iff u(x)\,R^{\ast}\,u(y).$$

2. **Utilitarianism (d'Aspremont–Gevers).** If $F$ satisfies independence of irrelevant alternatives, strong Pareto, anonymity and invariance under cardinal unit comparability, then $F$ is utilitarian: $x\,R_u\,y$ iff $\sum_{i\in N}u_i(x)\ge\sum_{i\in N}u_i(y)$.
3. **Leximin (d'Aspremont–Gevers).** If $F$ satisfies independence of irrelevant alternatives, strong Pareto, anonymity, Hammond equity and invariance under ordinal level comparability, then $F$ is the leximin rule.
4. **Weighted utilitarianism (Roberts).** If $F$ satisfies independence of irrelevant alternatives, weak Pareto, continuity and invariance under cardinal unit comparability, then there is a nonzero vector $\lambda\in\mathbb{R}^N$ with $\lambda_i\ge 0$ for all $i$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

    $$\sum_{i\in N}\lambda_i u_i(x)>\sum_{i\in N}\lambda_i u_i(y)\implies x\,P_u\,y.$$

These results show how the informational basis of a social welfare functional, encoded by its invariance class, determines the form of the social ranking: ordinal non-comparable information leads back to Arrow's impossibility, unit comparability leads to utilitarian rules, and level comparability leads to rank-based rules such as leximin.

## Expansion

1. Prove the strong neutrality lemma: using $\lvert X\rvert\ge 3$, unrestricted domain and independence, the social ranking of two alternatives depends only on their utility vectors and not on their names, with Pareto indifference handling pairs with equal utility vectors. Define $R^{\ast}$ on $\mathbb{R}^N$ by $v\,R^{\ast}\,w$ iff $x\,R_u\,y$ for some (equivalently, every) $u$ and distinct $x,y$ with $u(x)=v$ and $u(y)=w$, and check that $R^{\ast}$ is an ordering.
2. Transfer each axiom to $R^{\ast}$: the Pareto conditions become monotonicity of $R^{\ast}$, anonymity becomes invariance under permutations of coordinates, and $\Phi$-invariance of $F$ becomes invariance of $R^{\ast}$ under the coordinatewise action of $\Phi$.
3. Utilitarianism: cardinal unit comparability gives $v\,R^{\ast}\,w$ iff $(v-w)\,R^{\ast}\,0$, so $R^{\ast}$ is determined by $D=\{d : d\,R^{\ast}\,0\}$, which is closed under addition and positive scaling. For $d$ with $\sum_i d_i=0$, summing the cyclic permutations of $d$ and using anonymity and transitivity shows $d\,I^{\ast}\,0$. Writing a general $d$ as such a vector plus $\tfrac{1}{n}\big(\sum_i d_i\big)(1,\dots,1)$ and applying strong Pareto yields $d\,R^{\ast}\,0$ iff $\sum_i d_i\ge 0$.
4. Leximin: ordinal level comparability allows any configuration of finitely many utility levels to be rescaled by a common increasing map, and Hammond equity together with strong Pareto and anonymity propagates priority to the worst-off position; an induction on the number of individuals whose levels differ yields the leximin ordering.
5. Weighted utilitarianism: Roberts's weak welfarism lemma gives an ordering of $\mathbb{R}^N$ compatible with the strict comparisons of $F$; cardinal unit comparability makes the set of vectors strictly preferred to $0$ a convex cone containing the strictly positive orthant, and continuity with a separating hyperplane argument gives the nonnegative weights $\lambda$.

## Depends on

- [Social Welfare Functionals and Comparability](social-welfare-functionals-and-comparability.md)

## Proof depends on

- [Social Welfare Functionals and Comparability](social-welfare-functionals-and-comparability.md)

## Sources

- Claude d'Aspremont and Louis Gevers, "Equity and the Informational Basis of Collective Choice", *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061).
- Kevin W. S. Roberts, "Interpersonal Comparability and Social Choice Theory", *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002).
