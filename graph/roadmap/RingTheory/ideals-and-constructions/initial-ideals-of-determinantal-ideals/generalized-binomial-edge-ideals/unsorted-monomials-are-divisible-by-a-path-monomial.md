# An unsorted monomial is divisible by the leading monomial of a path binomial

Let $G$ be a finite simple graph on a totally ordered vertex set $V$, let $d>1$ be an integer and let $m$ be a monomial in the variables $p_{i,x}$ with $1\le i\le d$ and $x\in V$. Suppose that $m$ is not [sorted](sorted-monomials-are-least-in-their-class.md): there are vertices $x<y$ in the same connected component of the subgraph of $G$ induced on the vertices whose variables occur in $m$, and rows $i<j$, with $p_{i,x}\mid m$ and $p_{j,y}\mid m$.

Then there are an [admissible path](admissible-paths-and-antitone-labels.md) $\pi=(v_0,\ldots,v_r)$ of $G$ from some $x'$ to some $y'$ and a strictly $\pi$-antitone map $\kappa$ such that

$$
p_{\kappa(r),x'}\;p_{\kappa(0),y'}\prod_{k=1}^{r-1}p_{\kappa(k),v_k}\quad\text{divides}\quad m .
$$

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Admissible paths and antitone row labels](admissible-paths-and-antitone-labels.md)
- [Each monomial is congruent to exactly one sorted monomial, the least in its class](sorted-monomials-are-least-in-their-class.md), for the notion of a sorted monomial

## Expansion

Compare the statement with the cited lemma. The proof is a minimal choice of a pair of vertices and a path, and uses only the definitions.

## Sources

- J. Rauh, *Generalized binomial edge ideals*, *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414, <https://doi.org/10.1016/j.aam.2012.08.009>; in the numbering of arXiv:1210.7960v1, Definition 1, p. 2, and Lemma 3, pp. 2–3 (not read; unverified), for admissible paths and for the reduction question.
- The statement is derived here.
