# Consensus halving

A consensus halving splits an interval into two parts that every one of finitely many agents values equally; the number of cut points used measures the complexity of the split.

**Setting.** Let $n\ge 1$ and let $\mu_1,\dots,\mu_n$ be finite Borel measures on $[0,1]$, each absolutely continuous with respect to Lebesgue measure. For $k\ge 0$, a $k$-cut division consists of points $0=t_0\le t_1\le\dots\le t_k\le t_{k+1}=1$ and labels $\ell_0,\dots,\ell_k\in\{+,-\}$, and determines

$$
A^{+}=\bigcup_{r:\ \ell_r=+}[t_r,t_{r+1}],\qquad A^{-}=\bigcup_{r:\ \ell_r=-}[t_r,t_{r+1}].
$$

**Definition (consensus halving).** A $k$-cut division is a consensus halving for $\mu_1,\dots,\mu_n$ if

$$
\mu_j(A^{+})=\mu_j(A^{-})\qquad\text{for every } j\in\{1,\dots,n\}.
$$

For $\varepsilon>0$ it is an $\varepsilon$-consensus halving if $|\mu_j(A^{+})-\mu_j(A^{-})|\le\varepsilon$ for every $j$.

**Conventions.**

- Absolute continuity makes cut points and degenerate intervals null, so endpoint overlaps are irrelevant and $\mu_j(A^{+})+\mu_j(A^{-})=\mu_j([0,1])$; a consensus halving gives $\mu_j(A^{+})=\tfrac12\mu_j([0,1])$.
- Adjacent intervals with equal labels may be merged, so only label changes count as cuts.
- A zero measure imposes no condition. Normalizing a nonzero measure preserves exact consensus halving; for approximate halving, divide its absolute error tolerance by its total mass when normalizing.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. W. Simmons, F. E. Su, Consensus-halving via theorems of Borsuk-Ulam and Tucker, Mathematical Social Sciences 45 (2003), 15–25: [doi:10.1016/s0165-4896(02)00087-2](https://doi.org/10.1016/s0165-4896(02)00087-2).
