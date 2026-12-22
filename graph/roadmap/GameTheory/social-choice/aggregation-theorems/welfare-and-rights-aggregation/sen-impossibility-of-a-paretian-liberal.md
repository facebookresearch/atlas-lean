# Sen's impossibility of a Paretian liberal

Let $N=\{1,\dots,n\}$ with $n\ge 2$, and let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$. There is no social decision function with unrestricted domain $\mathcal{R}(X)^N$ that satisfies both the weak Pareto principle and minimal liberalism.

## Remarks

The source's claims beyond the statement above. This is Theorem II of Sen (1970, Section II, p. 154). It strengthens Theorem I there (p. 153), whose liberalism condition (Condition L) gives every individual a pair of alternatives over which that individual is decisive. Sen's proof exhibits, for each case, a set of three or four alternatives with no best element (p. 154).

## Expansion

Suppose $f$ is such a social decision function, with individual $j$ decisive over $\{x,y\}$ and individual $k\ne j$ decisive over $\{z,w\}$. In each case below, choose a profile in which the stated individuals rank the named alternatives as indicated (with all remaining alternatives ranked below them in any order), and in which every other individual $i\notin\{j,k\}$ ranks the named alternatives in any order compatible with the unanimity used; such profiles exist by unrestricted domain.

1. The two pairs coincide, say both are $\{x,y\}$. Let $x\,P_j\,y$ and $y\,P_k\,x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,x$, contradicting the asymmetry of the strict part $P^f$.
2. The pairs share exactly one alternative; after relabeling, $j$ is decisive over $\{x,y\}$ and $k$ over $\{y,z\}$ with $x,y,z$ distinct. Let $j$ rank $z\,P_j\,x\,P_j\,y$, let $k$ rank $y\,P_k\,z\,P_k\,x$, and let every other individual rank $z$ above $x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,z$, and since everyone prefers $z$ to $x$, the weak Pareto principle gives $z\,P^f\,x$. This is a strict social cycle on $\{x,y,z\}$.
3. The pairs are disjoint, with $x,y,z,w$ distinct. Let $j$ rank $w\,P_j\,x\,P_j\,y\,P_j\,z$, let $k$ rank $y\,P_k\,z\,P_k\,w\,P_k\,x$, and let every other individual rank $w$ above $x$ and $y$ above $z$. Decisiveness gives $x\,P^f\,y$ and $z\,P^f\,w$, while the weak Pareto principle gives $w\,P^f\,x$ and $y\,P^f\,z$. Hence $x\,P^f\,y\,P^f\,z\,P^f\,w\,P^f\,x$, a strict social cycle.

In every case the alternatives in the cycle form a finite nonempty set $S$ in which every element is strictly beaten by another element of $S$, so $S$ has no best element for $R^f$. This contradicts the requirement that $R^f$ generate a choice function.

## Depends on

- [Social decision function and minimal liberalism](social-decision-function-and-minimal-liberalism.md)

## Sources

- [Amartya Sen, *The Impossibility of a Paretian Liberal*, *Journal of Political Economy* 78(1):152–157, 1970](https://doi.org/10.1086/259614), Section II: Definition 3 (pp. 152–153), Theorem II and its proof (p. 154).
