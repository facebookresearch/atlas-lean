# A periodic sequence has `O(√n)` LZ78 phrases

Let $s : ℕ → A$ have period $p$
(hypothesis `hs`, $s(i + p) = s(i)$ for every $i$) with $p > 0$ (hypothesis `hp`). For every
$n$, the LZ78 parse of $s(0) s(1) \dots s(n - 1)$ has at most $\sqrt{2 p n} + 1$ phrases.
At most $p$ distinct phrases have each length, and only the last phrase can repeat.
