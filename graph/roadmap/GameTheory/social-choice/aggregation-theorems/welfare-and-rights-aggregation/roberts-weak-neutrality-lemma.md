# Roberts's weak neutrality lemma

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$ and strict parts $P_u$. Suppose $F$ satisfies independence of irrelevant alternatives, weak Pareto and continuity.

1. *Strict neutrality.* For all distinct $x,y\in X$, all distinct $x',y'\in X$ and all profiles $u,u'\in\mathcal{U}$ with $u(x)=u'(x')$ and $u(y)=u'(y')$,

    $$x\,P_u\,y\implies x'\,P_{u'}\,y'.$$

2. *Induced ordering on utility vectors.* Define the strict relation $P^{\ast}$ on $\mathbb{R}^N$ by $v\,P^{\ast}\,w$ iff $x\,P_u\,y$ for some (equivalently, by part 1, every) $u\in\mathcal{U}$ and distinct $x,y\in X$ with $u(x)=v$ and $u(y)=w$. Then $P^{\ast}$ is the strict part of a continuous ordering $R^{\ast}$ on $\mathbb{R}^N$ satisfying weak Pareto ($v\gg w\implies v\,P^{\ast}\,w$) and, for every $u\in\mathcal{U}$ and all $x,y\in X$, $u(x)\,P^{\ast}\,u(y)\implies x\,P_u\,y$.

## Expansion

1. *Pareto indifference from weak Pareto and continuity.* Under the continuity axiom of [Social welfare functional](social-welfare-functional.md), if $u(x)=u(y)=a$, then for every $\varepsilon>0$ weak Pareto gives $x\,P_{u^{\varepsilon}}\,y$ at a profile $u^{\varepsilon}$ with $u^{\varepsilon}(x)=a+\varepsilon(1,\dots,1)$ and $u^{\varepsilon}(y)=a$; letting $\varepsilon\downarrow 0$ and applying closedness of the upper and lower contour sets in $\mathbb{R}^N$ yields $x\,R_u\,y$, and symmetrically $y\,R_u\,x$.
2. *Strict neutrality and induced ordering.* Apply [Welfarism theorem (strong neutrality)](welfarism-strong-neutrality-theorem.md) to obtain the ordering $R^{\ast}$ on $\mathbb{R}^N$ with $x\,R_u\,y\iff u(x)\,R^{\ast}\,u(y)$ for all $u,x,y$, which gives part 1 and makes $P^{\ast}$ the strict part of $R^{\ast}$. Transferring weak Pareto and continuity of $F$ to $R^{\ast}$ yields $v\gg w\implies v\,P^{\ast}\,w$ and continuity of $R^{\ast}$ on $\mathbb{R}^N$.

## Depends on

- [Social welfare functional](social-welfare-functional.md)

## Proof depends on

- [Welfarism theorem (strong neutrality)](welfarism-strong-neutrality-theorem.md)

## Sources

- Kevin W. S. Roberts, "Interpersonal Comparability and Social Choice Theory", *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002), Theorem 1 (p. 428).
