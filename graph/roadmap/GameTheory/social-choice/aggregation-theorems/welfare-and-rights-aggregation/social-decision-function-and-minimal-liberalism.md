# Social decision function and minimal liberalism

Let $N=\{1,\dots,n\}$ be a finite set of individuals and $X$ a set of alternatives. An ordering of $X$ is a complete and transitive binary relation on $X$, and $\mathcal{R}(X)$ denotes the set of orderings of $X$. For a binary relation $R$ on $X$, its strict part $P$ is given by $x\,P\,y$ iff $x\,R\,y$ and not $y\,R\,x$. A preference profile is a tuple $R=(R_1,\dots,R_n)\in\mathcal{R}(X)^N$, and $P_i$ denotes the strict part of $R_i$.

A *social decision function* on a domain $\mathcal{D}\subseteq\mathcal{R}(X)^N$ assigns to each profile $R\in\mathcal{D}$ a reflexive and complete binary relation $R^f$ on $X$ whose strict part $P^f$ is acyclic: there is no finite sequence $x_1,\dots,x_k$ of alternatives with $x_1\,P^f\,x_2$, $x_2\,P^f\,x_3$, $\dots$, $x_{k-1}\,P^f\,x_k$ and $x_k\,P^f\,x_1$.

- The social decision function has *unrestricted domain* if $\mathcal{D}=\mathcal{R}(X)^N$.
- It satisfies the *weak Pareto principle* if, for every $R\in\mathcal{D}$ and all $x,y\in X$, $x\,P_i\,y$ for every $i\in N$ implies $x\,P^f\,y$.
- An individual $i$ is *decisive over* a pair $\{x,y\}$ of distinct alternatives if, for every $R\in\mathcal{D}$, $x\,P_i\,y$ implies $x\,P^f\,y$ and $y\,P_i\,x$ implies $y\,P^f\,x$.
- It satisfies *minimal liberalism* if there are distinct individuals $j,k\in N$ and pairs $\{x,y\}$ and $\{z,w\}$ of distinct alternatives such that $j$ is decisive over $\{x,y\}$ and $k$ is decisive over $\{z,w\}$.

## Depends on

None beyond binary relations and orderings.

## Sources

- Amartya Sen, "The Impossibility of a Paretian Liberal", *Journal of Political Economy* 78(1):152–157, 1970, [doi:10.1086/259614](https://doi.org/10.1086/259614), Section II: Conditions U and P (p. 153) and Condition $L^{\ast}$, minimal liberalism (p. 154).
