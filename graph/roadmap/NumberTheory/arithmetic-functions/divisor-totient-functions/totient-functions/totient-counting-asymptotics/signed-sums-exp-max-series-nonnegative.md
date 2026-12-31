# Signed sums of exponentials of maxima of convergent series are nonnegative

Let $W$ be a finite set, let $w_0, w_1, \ldots$ be positive real numbers, and for each
$\eta \in W$ let $D_0(\eta), D_1(\eta), \ldots$ be nonnegative real numbers such that
$\sum_{j \ge 0} w_j D_j(\eta) < \infty$. For each nonempty subset $T \subseteq W$, put
$M_j(T) = \max_{\eta \in T} D_j(\eta)$ for every $j \ge 0$. Then
$\sum_{j \ge 0} w_j M_j(T) < \infty$ for every nonempty $T \subseteq W$, and

$$
\sum_{\varnothing \ne T \subseteq W} (-1)^{|T| - 1}
\exp\Bigl(-\sum_{j \ge 0} w_j M_j(T)\Bigr) \ge 0.
$$

For $W = \emptyset$ the sum is empty and equals $0$.

## Depends on

None.

## Proof depends on

- [Finite signed sums of exponentials of maxima are nonnegative](finite-signed-sum-exp-max-nonnegative.md)

## Sources

- The statement and its proof are derived here.
