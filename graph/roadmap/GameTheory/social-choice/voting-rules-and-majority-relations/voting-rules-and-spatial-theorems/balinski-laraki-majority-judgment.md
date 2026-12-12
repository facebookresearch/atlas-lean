# Balinski-Laraki majority judgment theorem

When judges grade candidates on a common scale, the anonymous, unanimous, monotone and continuous grade aggregators that respect every strictly increasing change of the scale and that no judge can manipulate toward his own grade are exactly the order statistics, and the median grade is the one hardest to move in either direction.

**Setting.** Grades lie in a closed real interval $\Lambda=[\lambda_-,\lambda_+]$ with $\lambda_-<\lambda_+$. With $n\ge 1$ judges, a social grading function $g:\Lambda^n\to\Lambda$ is assumed anonymous (symmetric), unanimous ($g(r,\dots,r)=r$), weakly increasing in each argument, and continuous. For $r\in\Lambda^n$ let $r_{(1)}\ge r_{(2)}\ge\dots\ge r_{(n)}$ be the grades in nonincreasing order; the $k$-th order function is $g_k(r)=r_{(k)}$.

**Definition (strategy-proof in grading).** $g$ is strategy-proof in grading if no judge $j$ with true grade $r_j$ can, by reporting $r_j'$, move the final grade strictly closer to $r_j$:

$$
|g(r_j',r_{-j})-r_j|\ \ge\ |g(r)-r_j|\quad\text{for all } r,\ j,\ r_j'.
$$

**Theorem (Balinski and Laraki 2007).** An anonymous, unanimous, monotone, continuous social grading function that commutes with every strictly increasing bijection of the grade interval is strategy-proof in grading if and only if it is an order function $g_k$ for some $k\in\{1,\dots,n\}$. Among order functions, at most $k-1$ judges grade strictly above $g_k(r)$ and at most $n-k$ strictly below it, so in the worst case the largest group of judges with an interest in moving the grade one way has $\max(k-1,\,n-k)$ members. (If all grades tie, no judge has such an interest, whatever $k$ is.) This worst-case number is smallest exactly when

$$
\min(k,\,n-k+1)\ \text{ is maximized exactly at the middlemost } k\in\left\{\left\lfloor \tfrac{n+1}{2}\right\rfloor,\left\lceil \tfrac{n+1}{2}\right\rceil\right\}.
$$

The majority grade is the middlemost order function, with the lower middlemost $k=\tfrac{n}{2}+1$ when $n$ is even.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Show that each order function satisfies the axioms and is strategy-proof in grading, since the outcome, as a function of one judge's grade, is that grade clamped between the $k$-th and the $(k-1)$-th highest of the other grades, where a missing one (for $k=n$ or $k=1$) is replaced by the end point $\lambda_-$ or $\lambda_+$ of $\Lambda$. So a judge whose true grade lies above (below) the outcome cannot raise (lower) it.
- Conversely, use anonymity, monotonicity, continuity and invariance under the strictly increasing bijections of the grade interval to show that strategy-proofness forces $g$ to select a fixed rank of the reported grades. The invariance is needed: the median of two grades and a fixed interior value satisfies the other conditions.
- Count the judges strictly above and strictly below $g_k(r)$ and balance the two counts over $k$.

## Sources

- Balinski, M., Laraki, R. (2007). A theory of measuring, electing, and ranking. Proceedings of the National Academy of Sciences 104, 8720-8725 (original source).
- Related record, the authors' monograph: [Majority Judgment (MIT Press, 2011)](https://doi.org/10.7551/mitpress/9780262015134.003.0001).
