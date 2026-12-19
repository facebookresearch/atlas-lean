# Parallel tangent field along a surface path

Let $S \subseteq \mathbb{R}^3$ be a smooth embedded surface, expressed by the existence of a smooth regular local chart through every point of $S$. Let $a,b \in \mathbb{R}$ and let $t_0,\ldots,t_n$ be a finite subdivision with $t_0=a$, $t_n=b$, and $t_i<t_j$ whenever $i<j$.

Let $\gamma:[a,b]\to S$ be a continuous path made of these finitely many smooth arcs, smooth on each closed interval $[t_i,t_{i+1}]$. Smoothness on a closed arc is understood within that interval, including its endpoints.

A tangent field along the path assigns a vector $E(t)\in T_{\gamma(t)}S$ to each parameter $t\in[a,b]$. The parallel tangent field predicate holds exactly when the field is tangent at every parameter, continuous on the entire interval, smooth on each closed arc up to its ends, and satisfies $\langle E'(t),w\rangle=0$ for every interior point $t$ of every arc and every vector $w\in T_{\gamma(t)}S$.

## Remarks

The source's claims beyond the statement above. The source defines tangent fields and parallel tangent fields along a smooth curve, a parallel field being one with $v'(t)\perp T_{\gamma(t)}\Sigma$ for every $t$ (Section 16A, p. 134), and uses parallel fields along piecewise smooth curves in Proposition-Definition 16.2 (p. 134).

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, §§16A–B, pp. 134–135](https://arxiv.org/pdf/2012.11814v7#page=134).
