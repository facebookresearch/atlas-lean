# Roberts's weighted utilitarianism theorem

Let $N=\{1,\dots,n\}$ with $n\ge 1$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$ and strict parts $P_u$. If $F$ satisfies independence of irrelevant alternatives, weak Pareto and invariance under cardinal unit comparability, then there is a nonzero vector $\lambda\in\mathbb{R}^N$ with $\lambda_i\ge 0$ for all $i\in N$ such that, for every $u\in\mathcal{U}$ and all $x,y\in X$,

$$\sum_{i\in N}\lambda_i u_i(x)>\sum_{i\in N}\lambda_i u_i(y)\implies x\,P_u\,y.$$

The implication is one-way: when the weighted sums are equal, the theorem says nothing about how $R_u$ ranks $x$ and $y$.

## Expansion

1. Invariance under cardinal unit comparability contains invariance under common changes of origin ($a_i=a$ for all $i$ and $b=1$). Apply [Roberts's weak neutrality lemma](roberts-weak-neutrality-lemma.md) to obtain a continuous, weakly Paretian ordering $R^{\ast}$ of $\mathbb{R}^N$ with $u(x)\,P^{\ast}\,u(y)\implies x\,P_u\,y$ for all $u,x,y$.
2. Transfer only the weak form of invariance under individual changes of origin: for all $v,w,a\in\mathbb{R}^N$, $v\,P^{\ast}\,w\implies(v+a)\,R^{\ast}\,(w+a)$. Take $u\in\mathcal{U}$ and distinct $x,y$ with $u(x)=v$ and $u(y)=w$ (unrestricted domain). Weak welfarism gives $x\,P_u\,y$. The profile $u+a$ (with $(u+a)_i=u_i+a_i$) is obtained by an admissible transformation, so $x\,P_{u+a}\,y$. If $(w+a)\,P^{\ast}\,(v+a)$ held, weak welfarism at $u+a$ would give $y\,P_{u+a}\,x$; hence $(v+a)\,R^{\ast}\,(w+a)$ by completeness. This step uses the implication of step 1 forwards at $u$ and in contrapositive form at $u+a$; it does not show that $R^{\ast}$ preserves strict preference or indifference.
3. Apply Theorem 4.1 of d'Aspremont and Gevers (2002) (*weak weighted utilitarianism*): an ordering of $\mathbb{R}^N$ satisfying Weak Pareto$^{\ast}$ and the weak invariance of step 2 admits $\lambda\in\mathbb{R}^N_+\setminus\{0\}$ with $\sum_i\lambda_i v_i>\sum_i\lambda_i w_i\implies v\,P^{\ast}\,w$. Its proof applies a supporting hyperplane to the open convex set $\{s+p : s\,R^{\ast}\,0,\ p\gg 0\}$.
4. Combine steps 1 and 3: if $\sum_i\lambda_i u_i(x)>\sum_i\lambda_i u_i(y)$, then $u(x)\,P^{\ast}\,u(y)$ and so $x\,P_u\,y$.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)

## Proof depends on

- [Roberts's weak neutrality lemma](roberts-weak-neutrality-lemma.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 4.1: the weak invariance condition $W\,\mathrm{Inv}^{\ast}(a_i+u_i)$ and Theorem 4.1 with its proof; Section 3.4, Theorem 3.14 and the proof of its invariance clause, for step 2.
- Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002), the weighted-utilitarian characterization under cardinal unit comparability (not read; unverified).
