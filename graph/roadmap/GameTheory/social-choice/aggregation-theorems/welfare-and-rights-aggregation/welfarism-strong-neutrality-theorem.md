# Welfarism theorem (strong neutrality)

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$. If $F$ satisfies independence of irrelevant alternatives and Pareto indifference, then there is an ordering $R^{\ast}$ of $\mathbb{R}^N$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

$$x\,R_u\,y\iff u(x)\,R^{\ast}\,u(y).$$

## Expansion

1. Show neutrality across distinct pairs: using $\lvert X\rvert\ge 3$, unrestricted domain, independence of irrelevant alternatives and Pareto indifference, for any distinct $x,y\in X$ and distinct $x',y'\in X$ and any profiles $u,u'\in\mathcal{U}$ with $u(x)=u'(x')$ and $u(y)=u'(y')$, prove $x\,R_u\,y\iff x'\,R_{u'}\,y'$.
2. Handle equal utility vectors: by Pareto indifference, whenever $u(x)=u(y)$ we have $x\,I_u\,y$.
3. Define $v\,R^{\ast}\,w$ iff $x\,R_u\,y$ for some (equivalently, every) $u\in\mathcal{U}$ and distinct $x,y\in X$ with $u(x)=v$ and $u(y)=w$, and verify that $R^{\ast}$ is complete and transitive on $\mathbb{R}^N$ (using $\lvert X\rvert\ge 3$ for transitivity).

## Depends on

- [Social welfare functional](social-welfare-functional.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.3: Theorem 3.5 (formal welfarism from Strong neutrality under domain universality) and Theorem 3.7 (on the universal domain, Pareto indifference and Binary independence imply Strong neutrality; its proof uses $\lvert X\rvert\ge 3$).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061), Lemmas 2 and 3 (not read; unverified).
