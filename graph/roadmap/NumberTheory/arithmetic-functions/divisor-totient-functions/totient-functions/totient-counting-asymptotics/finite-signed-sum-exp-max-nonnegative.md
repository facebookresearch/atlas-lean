# Finite signed sums of exponentials of maxima are nonnegative

Let $W$ be a finite set, let $K \in \mathbb{Z}_{\ge 0}$, let $w_0, \ldots, w_{K-1}$ be positive
real numbers, and for each $\eta \in W$ let $D_0(\eta), \ldots, D_{K-1}(\eta)$ be nonnegative
real numbers. For each nonempty subset $T \subseteq W$ and each $j \in \{0, \ldots, K - 1\}$,
put $M_j(T) = \max_{\eta \in T} D_j(\eta)$. Then

$$
\sum_{\varnothing \ne T \subseteq W} (-1)^{|T| - 1}
\exp\Bigl(-\sum_{j=0}^{K-1} w_j M_j(T)\Bigr) \ge 0.
$$

For $W = \emptyset$ the sum is empty and equals $0$. For $K = 0$ and $W \ne \emptyset$, each
inner sum is $0$, each exponential is $1$, and the signed sum equals $1$.

## Depends on

None.

## Proof depends on

- [Counting a union by its intersections](../../../../../Combinatorics/elementary-enumeration/inclusion-exclusion-principle/counting-a-union-by-its-intersections.md):
  for the alternating-sign inclusion-exclusion identity applied to the tail boxes.

## Sources

- The statement and its proof are derived here.
