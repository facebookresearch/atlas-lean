# Integer-power bound for a natural step budget

Let $T:\mathbb N\to\mathbb N$ and write $r=p/q\in\mathbb Q$ in reduced form with $p\in\mathbb Z$ and $q>0$. The integer-power bound of exponent $r$ on $T$ means that some $K\in\mathbb N$ satisfies

$$
T(n)^q\le K n^{\max(p,0)}\qquad\text{for every }n\ge2.
$$

This inequality imposes no condition on $T(0)$ or $T(1)$. For example, the exponent $1.9992=2499/1250$ gives $T(n)^{1250}\le K n^{2499}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`BigO`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L48-L51).
