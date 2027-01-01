# The critical two-point norm as a limit from below for prescribed Cayley generators

Let $\Lambda$ be a group failing the right Følner condition from the [labelled-bond model](labelled-independent-bond-law.md). Thus for some finite $K\subseteq\Lambda$ and some $\varepsilon>0$, every finite nonempty $A\subseteq\Lambda$ has $|(Ak)\setminus A|\ge\varepsilon|A|$ for at least one $k\in K$. Fix a finite symmetric generating set $S$ of $\Lambda$ with $1\notin S$. Use the simple Cayley graph with vertex set $\Lambda$ and one bond for each distinct unordered pair $\{x,xs\}$, $x\in\Lambda$, $s\in S$, and retain the bonds independently with probability $p\in[0,1]$.

Write $\tau_p(x,y)=P_p(x\leftrightarrow y)$ for the two-point function, and $p_c$ for the infimum of the parameters at which the probability of some infinite cluster is positive. Let $N(p)\in[0,\infty]$ be the infimum of the norms $\|T\|$ of the bounded operators $T$ on complex $\ell^2(\Lambda)$ whose matrix is $(\tau_p(x,y))_{x,y\in\Lambda}$, that is, with $(T\delta_y)(x)=\tau_p(x,y)$ for all $x,y\in\Lambda$, and $N(p)=\infty$ when there is no such operator. Then the critical norm is the supremum of the norms below it:

$$\sup_{p\in[0,1],\ p<p_c}N(p)=N(p_c).$$

This is an equality in $[0,\infty]$; it does not say that $N(p_c)$ is finite. Finiteness is the separate statement [critical two-point operator boundedness for prescribed Cayley generators](cayley-critical-two-point-boundedness.md).

**Conventions.** Use the right Følner condition and the right-multiplication Cayley graph, with the labelled-bond framework above restricted to distinct Cayley edges.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Right Følner condition](independent-bond-percolation-with-edge-labels/right-folner.md)
- [Labelled Cayley graph](independent-bond-percolation-with-edge-labels/cayley.md)
- [Critical threshold](independent-bond-percolation-with-edge-labels/pc.md)
- [Two-point connection probability](independent-bond-percolation-with-edge-labels/two-point.md)
- [Operator norm of the two-point kernel](independent-bond-percolation-with-edge-labels/operator-norm.md)

## Proof depends on

- [Critical probability of a graph of bounded degree](critical-probability-of-a-bounded-degree-graph.md), for $p_c>0$
- [Clusters grow with the parameter in the common-label coupling](independent-bond-percolation-with-edge-labels/cluster-retained-labels-mono.md), for the monotonicity of $\tau_p(x,y)$ in $p$

## Proof outline

For fixed $x$ and $y$, $\tau_p(x,y)$ is nondecreasing in $p$. It is also lower semicontinuous in $p$: it is the supremum over $r$ of the probability that an open path of length at most $r$ joins $x$ to $y$, which is a polynomial in $p$. Let $T_p$ be the matrix $(\tau_p(x,y))_{x,y\in\Lambda}$. It is symmetric with nonnegative entries, so

$$N(p)=\sup_{x\in\Lambda,\ n\ge1}T_p^n(x,x)^{1/n}\in[0,\infty].$$

Each $T_p^n(x,x)$ is a sum of products of two-point functions. Both properties pass to sums and products of nonnegative functions, to $n$-th roots and to suprema, so $N$ is nondecreasing and lower semicontinuous, hence left-continuous on $(0,1]$. A group that fails the right Følner condition is infinite, so the Cayley graph is infinite, connected and of bounded degree, and $p_c>0$. Left-continuity at $p_c$ is the stated identity.

## Expansion

Write separate pages for the two facts that the outline takes from the sources below: the norm of a symmetric matrix with nonnegative entries as a supremum over the diagonal entries of its powers, and the left-continuity of the two-point function in $p$. Both hold beyond Cayley graphs, and failure of the right Følner condition enters only because it makes $\Lambda$ infinite. Keep this identity separate from [boundedness at the critical parameter](cayley-critical-two-point-boundedness.md) and from the [threshold gap and nonuniqueness conclusions](cayley-nonuniqueness-gap-for-prescribed-generators.md); its proof uses neither.

## Sources

- T. Hutchcroft, [*Percolation on hyperbolic graphs*](https://doi.org/10.1007/s00039-019-00498-0), Geometric and Functional Analysis 29 (2019), 766–810: Section 2, p. 772, for the two-point matrix $T_p$ and its norm on $\ell^2$, which is $N(p)$ here; Proposition 2.2, p. 773, for the norm of a symmetric matrix with nonnegative entries as the supremum of the $n$-th roots of the diagonal entries of its $n$-th powers; and the proof of Lemma 5.5, p. 800, where a bound on sums of two-point functions passes from $p<p_c$ to $p_c$ by left-continuity.
- T. Hutchcroft, [*Critical percolation on any quasi-transitive graph of exponential growth has no infinite clusters*](https://doi.org/10.1016/j.crma.2016.07.013), C. R. Acad. Sci. Paris, Ser. I 354 (2016), 944–947: Lemma 2 and its proof, p. 946, for the lower semicontinuity and left-continuity of $\tau_p(x,y)$ in $p$ and for the fact that suprema keep lower semicontinuity.
- The identity itself is not stated in these papers; it is derived here from the facts they are cited for.
- OpenAI math repository.
