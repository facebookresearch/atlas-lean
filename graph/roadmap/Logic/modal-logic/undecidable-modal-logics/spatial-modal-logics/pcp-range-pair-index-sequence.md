# Pair markers select one index at each step before the comparison time

Let $M$ be a topological temporal model over the nonnegative integers in their usual order, let $k\ge 1$ be an integer, and fix pairwise distinct spatial variables $r,p_1,\ldots,p_k$. For a spatial term $\tau$, let $\Box^\forall\tau$ be the formula asserting that its extension at the current time is the whole spatial universe. Set $\rho=\Box^\forall r$ and $\pi_i=\Box^\forall p_i$ for $1\le i\le k$. At time $t$, $\Diamond_F$ and $\Box_F$ quantify existentially and universally, respectively, over times strictly greater than $t$. Write $\Box_F^+\psi$ for $\psi\land\Box_F\psi$, and take an empty conjunction to be true. Define the range and pair conjuncts by

$$\begin{aligned}
\varphi_{\mathrm{range}}&=\rho\land\Diamond_F\neg\rho\land\Box_F(\neg\rho\to\Box_F\neg\rho),\\
\varphi_{\mathrm{pair}}&=\Box_F^+\left(\Diamond_F\rho\to\left[\left(\bigvee_{i=1}^k\pi_i\right)\land\bigwedge_{1\le i<j\le k}\neg(\pi_i\land\pi_j)\right]\right).
\end{aligned}$$

Suppose $M$ satisfies both conjuncts at time $0$ and satisfies $\rho$ at some time $N\ge 1$. Then $M$ satisfies $\rho$ at every time $j$ with $0\le j\le N$, and there is a unique sequence $(i_1,\ldots,i_N)\in\{1,\ldots,k\}^N$ such that $M$ satisfies $\pi_{i_j}$ at time $j-1$ for every $1\le j\le N$.

## Depends on

- [Model](../model.md)
- [Term](../term.md)
- [Satisfies](../satisfies.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence Research 23 (2005), doi:10.1613/jair.1537, Appendix B.2, proof of Theorem 3.6, range and pair conjuncts and the index sequence extracted after equation (22), pp. 204–205.
