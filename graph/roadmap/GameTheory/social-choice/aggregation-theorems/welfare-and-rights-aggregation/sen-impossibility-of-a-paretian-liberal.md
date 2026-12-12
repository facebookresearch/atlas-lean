# Sen's Impossibility of a Paretian Liberal

No rule that always produces acyclic social preferences can give two individuals even minimal personal rights while also respecting unanimous strict preferences.

## Statement

Let $N=\{1,\dots,n\}$ with $n\ge 2$, and let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$. There is no social decision function on the unrestricted domain $\mathcal{R}(X)^N$ that satisfies both the weak Pareto principle and minimal liberalism.

In words: as soon as two individuals each hold a personal right to decide the social ranking of one pair of alternatives, the unanimity principle can force a strict social cycle, so no rule producing acyclic social preferences on every profile can respect both.

**Proof sketch.** Suppose $f$ is such a social decision function, with individual $j$ decisive over $\{x,y\}$ and individual $k\ne j$ decisive over $\{z,w\}$. In each case below, choose a profile in which the stated individuals rank the named alternatives as indicated (with all remaining alternatives ranked below them in any order), and in which every other individual $i\notin\{j,k\}$ ranks the named alternatives in any order compatible with the unanimity used; such profiles exist by unrestricted domain.

1. The two pairs coincide, say both are $\{x,y\}$. Let $x\,P_j\,y$ and $y\,P_k\,x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,x$, contradicting the asymmetry of the strict part $P^f$.
2. The pairs share exactly one alternative; after relabeling, $j$ is decisive over $\{x,y\}$ and $k$ over $\{y,z\}$ with $x,y,z$ distinct. Let $j$ rank $z\,P_j\,x\,P_j\,y$, let $k$ rank $y\,P_k\,z\,P_k\,x$, and let every other individual rank $z$ above $x$. Decisiveness gives $x\,P^f\,y$ and $y\,P^f\,z$, and since everyone prefers $z$ to $x$, the weak Pareto principle gives $z\,P^f\,x$. This is a strict social cycle on $\{x,y,z\}$.
3. The pairs are disjoint, with $x,y,z,w$ distinct. Let $j$ rank $w\,P_j\,x\,P_j\,y\,P_j\,z$, let $k$ rank $y\,P_k\,z\,P_k\,w\,P_k\,x$, and let every other individual rank $w$ above $x$ and $y$ above $z$. Decisiveness gives $x\,P^f\,y$ and $z\,P^f\,w$, while the weak Pareto principle gives $w\,P^f\,x$ and $y\,P^f\,z$. Hence $x\,P^f\,y\,P^f\,z\,P^f\,w\,P^f\,x$, a strict social cycle.

In every case the strict part of the social relation fails to be acyclic, a contradiction.

## Depends on

- [Social Welfare Functionals and Comparability](social-welfare-functionals-and-comparability.md)

## Proof depends on

- [Social Welfare Functionals and Comparability](social-welfare-functionals-and-comparability.md)

## Sources

- Amartya Sen, "The Impossibility of a Paretian Liberal", *Journal of Political Economy* 78(1):152–157, 1970, [doi:10.1086/259614](https://doi.org/10.1086/259614).
