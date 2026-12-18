# Barbanel's super envy-free division

A division in which every player values his own piece above a fair share and every other piece below it exists exactly when the players' measures are linearly independent.

**Setting.** Let $(C,\mathcal{F})$ be a measurable space, $n\ge 2$, and $\mu_1,\dots,\mu_n$ nonatomic probability measures on $\mathcal{F}$. A measurable partition $(A_1,\dots,A_n)$ of $C$ is super envy-free if

$$
\mu_i(A_i)>\tfrac1n\quad\text{and}\quad\mu_i(A_j)<\tfrac1n\qquad\text{for all } i\ne j.
$$

The measures are linearly independent if $\sum_ic_i\mu_i(S)=0$ for all $S\in\mathcal{F}$ with real $c_i$ forces $c=0$.

**Theorem (Barbanel 1996).** A super envy-free partition exists if and only if $\mu_1,\dots,\mu_n$ are linearly independent.

## Expansion

- Necessity: a nontrivial relation $\sum_ic_i\mu_i=0$ has $\sum_ic_i=0$ (evaluate at $C$). For a super envy-free partition, $D=(\mu_i(A_j))-\tfrac1n\mathbf{J}$ has positive diagonal, negative off-diagonal entries and zero row sums, so its left kernel is spanned by a strictly positive vector; $c^{\top}D=0$ with $\sum_ic_i=0$ forces $c=0$.
- Sufficiency: by Dubins-Spanier the value matrices of $n$-partitions form a compact convex set; linear independence makes it contain a relative neighborhood of $\tfrac1n\mathbf{J}$ in the affine space of matrices with unit row sums.
- Move from $\tfrac1n\mathbf{J}$ slightly toward $\mathbf{I}$ inside that neighborhood to get diagonal entries above and off-diagonal entries below $1/n$.

## Depends on

None.

## Proof depends on

- [Dubins-Spanier convexity of partition values](dubins-spanier-partition-convexity.md)

## Sources

- J. B. Barbanel, Super Envy-Free Cake Division and Independence of Measures, Journal of Mathematical Analysis and Applications 197 (1996), 54–60: [doi:10.1006/s0022-247x(96)90006-2](https://doi.org/10.1006/s0022-247x(96)90006-2).
