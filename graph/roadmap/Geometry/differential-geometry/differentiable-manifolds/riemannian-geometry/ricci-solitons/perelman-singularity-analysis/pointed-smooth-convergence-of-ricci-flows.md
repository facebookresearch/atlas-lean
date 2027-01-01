# Pointed smooth convergence of Ricci flows

Consider smooth Ricci flows $(M_i,g_i(t),p_i)$ and $(M,g(t),p)$ on connected manifolds, based at time zero, with complete time-zero metrics. Let $-\infty\le a<0$. The limit flow is defined on $(a,0]$; the flows in the sequence need only be defined back to the times used in the comparison.

The sequence **converges smoothly in the pointed sense** to $(M,g(t),p)$ on $(a,0]$ if there are:

- connected open sets $V_i$ exhausting $M$, with $p\in V_i$ and $\overline{V_i}$ compact and contained in $V_{i+1}$;
- times $a_i<0$ decreasing to $a$, with $[a_i,0]$ in the time domain of the $i$th flow;
- smooth embeddings $F_i:V_i\to M_i$ with $F_i(p)=p_i$,

such that $F_i^*g_i(t)$ on $V_i\times[a_i,0]$ converges to $g(t)$ with all derivatives uniformly on compact subsets of $M\times(a,0]$. The maps are independent of time. At time zero, for every finite $r>0$ there is $k$ such that $B_{g_i(0)}(p_i,r)\subseteq F_i(V_k)$ for all $i\ge k$.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Riemannian distance](../../riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)

## Proof depends on

## Sources

- J. Morgan and G. Tian, [*Ricci Flow and the Poincaré Conjecture*](https://www.claymath.org/library/monographs/cmim03.pdf), Clay Mathematics Monographs 3 (2007), Definitions 5.3, 5.12 and 5.13 and Remark 5.4, pp. 84 and 90 (ordinary flows with complete time-zero slices).
