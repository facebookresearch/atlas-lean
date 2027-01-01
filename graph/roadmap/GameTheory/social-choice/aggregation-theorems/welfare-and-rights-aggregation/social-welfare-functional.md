# Social welfare functional

Let $N=\{1,\dots,n\}$ be a finite set of individuals and $X$ a set of alternatives, and write $\mathcal{R}(X)$ for the set of orderings (complete and transitive binary relations) of $X$. A *utility profile* is a function $u\colon X\to\mathbb{R}^N$, written $u(x)=(u_1(x),\dots,u_n(x))$, and $\mathcal{U}$ denotes the set of all utility profiles. A *social welfare functional* on a domain $\mathcal{D}\subseteq\mathcal{U}$ is a map $F\colon\mathcal{D}\to\mathcal{R}(X)$. Write $R_u=F(u)$, with strict part $P_u$ ($x\,P_u\,y$ iff $x\,R_u\,y$ and not $y\,R_u\,x$) and symmetric part $I_u$ ($x\,I_u\,y$ iff $x\,R_u\,y$ and $y\,R_u\,x$). The social welfare functional satisfies:

- *unrestricted domain* if $\mathcal{D}=\mathcal{U}$;
- *independence of irrelevant alternatives* if, for all $u,u'\in\mathcal{D}$ and $x,y\in X$ with $u(x)=u'(x)$ and $u(y)=u'(y)$, $x\,R_u\,y$ iff $x\,R_{u'}\,y$;
- *Pareto indifference* if $u(x)=u(y)$ implies $x\,I_u\,y$, for all $u\in\mathcal{D}$ and $x,y\in X$;
- *weak Pareto* if $u_i(x)>u_i(y)$ for every $i\in N$ implies $x\,P_u\,y$, for all $u\in\mathcal{D}$ and $x,y\in X$;
- *strong Pareto* if, for all $u\in\mathcal{D}$ and $x,y\in X$, $u_i(x)\ge u_i(y)$ for every $i\in N$ implies $x\,R_u\,y$, and if moreover $u_j(x)>u_j(y)$ for some $j\in N$, then $x\,P_u\,y$;
- *anonymity* if $R_{u^\sigma}=R_u$ for every permutation $\sigma$ of $N$ and every $u\in\mathcal{D}$ with $u^\sigma\in\mathcal{D}$, where $u^\sigma_i=u_{\sigma(i)}$;
- *Hammond equity* if, for all $u\in\mathcal{D}$, $x,y\in X$ and distinct $j,k\in N$ with $u_i(x)=u_i(y)$ for all $i\notin\{j,k\}$ and $u_k(y)<u_k(x)\le u_j(x)<u_j(y)$, we have $x\,R_u\,y$.

## Depends on

None beyond orderings and real-valued functions.

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 2.1 (social welfare functionals), Section 3.3 (Binary independence, Pareto indifference), Section 3.4 (Weak Pareto and Strong Pareto), Section 3.5 (Anonymity, and Hammond's equity$^{\ast}$ principle, stated there for social welfare orderings with the worse-off individual's gain allowed to bring the two individuals level).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061), the welfarist framework (not read; unverified).
- Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002) (not read; unverified).
- Peter J. Hammond, *Equity, Arrow's Conditions, and Rawls' Difference Principle*, *Econometrica* 44(4):793–804, 1976, [doi:10.2307/1913445](https://doi.org/10.2307/1913445), for the equity condition (not read; unverified).
