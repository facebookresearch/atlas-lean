# Iterated floor division by nonnegative integers

Let $m$ be any integer and let $n,k$ be nonnegative integers. Write $Q(a,b)=\lfloor a/b\rfloor$ for integers $a$ and $b>0$, and set $Q(a,0)=0$. Then $Q(Q(m,n),k)=Q(m,nk)$.

## Idea

For positive divisors, grouping blocks of size $n$ into larger blocks of $k$ leaves the same complete blocks as division by $nk$. Rounding is down, not towards zero: starting at $-7$ and dividing by $2$ and then $3$ gives $-4$ and then $-2$.

## Statements

- [Two floor quotients combine into one](statement.md) — `Int.fdiv_fdiv_eq_fdiv_mul`.
