# A class transported from a collar core retains its local values on that core

Let $n\ge 0$ be an integer, $R$ a commutative ring with unit, and $M$ a compact Hausdorff topological $n$-manifold with boundary. For $n>0$ the charts are modeled on the closed half-space $\mathbb R^{n-1}\times[0,\infty)$, with $\partial M$ given by the points on the bounding hyperplane in these charts. For $n=0$ take $M$ discrete and $\partial M=\varnothing$. Put $N=M\setminus\partial M$ and fix an $R$-orientation of $N$ with local generator $\mu_x\in H_n(N,N\setminus\{x\};R)$ at $x\in N$. Fix a homeomorphism $c$ from $\partial M\times[0,1)$ onto an open subset of $M$, with $c(y,0)=y$. For $0<t<1$, let $V_t=c(\partial M\times[0,t))$, $K_t=M\setminus V_t$, and $W_t=N\setminus K_t$. Let $\mu_t\in H_n(N,W_t;R)$ be the unique compact-set orientation class restricting to $\mu_x$ at every $x\in K_t$. Write $i_t:(N,W_t)\hookrightarrow(M,V_t)$ and $j_t:(M,\partial M)\hookrightarrow(M,V_t)$ for the pair inclusions, so the collar comparison transports $\mu_t$ to $(j_t)_*^{-1}(i_t)_*(\mu_t)$. For every $x\in K_t$, the image of this transported class under $(M,\partial M)\hookrightarrow(M,M\setminus\{x\})$ equals the image of $\mu_x$ under $(N,N\setminus\{x\})\hookrightarrow(M,M\setminus\{x\})$.

## Depends on

- [R-orientation of a topological manifold](homological-orientation.md)
- [Local orientation of a manifold at a point](local-orientation.md)
- [Relative singular homology of a pair of spaces](../homology-cohomology/singular-homology/relative-homology.md)
- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)
- [Topological collar data for a subspace](../../not-yet-classified/collar/collar.md)
- [Relative homology comparison for a supplied collar](../../not-yet-classified/collar/comparison.md)

## Proof depends on

- [Excision in relative singular homology](../homology-cohomology/excision.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002; 2015 reprinting), https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, §3.3, p. 253, relative fundamental class paragraph preceding Theorem 3.43; Lemma 3.27(a), pp. 236–238.
