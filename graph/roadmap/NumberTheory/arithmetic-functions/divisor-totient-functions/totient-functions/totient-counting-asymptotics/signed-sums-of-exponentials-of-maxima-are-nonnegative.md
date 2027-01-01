# Signed sums of exponentials of maxima are nonnegative

Let $W$ be a finite set, let $w_0,w_1,\dots$ be positive real numbers, and for each $\eta\in W$ let $D_0(\eta),D_1(\eta),\dots$ be nonnegative real numbers such that $\sum_jw_jD_j(\eta)<\infty$. For a nonempty $T\subseteq W$ put $M_j(T)=\max_{\eta\in T}D_j(\eta)$. Then $\sum_jw_jM_j(T)<\infty$ for every such $T$, and

$$
\sum_{\varnothing\ne T\subseteq W}(-1)^{|T|-1}\exp\Bigl(-\sum_{j\ge0}w_jM_j(T)\Bigr)\ \ge\ 0 .
$$

For $W=\varnothing$ the sum is empty and equal to $0$.

## Depends on

None.

## Proof depends on

- [Counting a union by its intersections](../../../../../Combinatorics/elementary-enumeration/inclusion-exclusion-principle/counting-a-union-by-its-intersections.md), for the algebraic identity behind the signs.

## Expansion

A good expansion writes each exponential, for finitely many indices $j$, as the mass of a box under a product of exponential distributions, applies inclusion and exclusion to the union of the boxes, and then lets the number of indices grow.

## Sources

- The statement and its proof are derived here.
