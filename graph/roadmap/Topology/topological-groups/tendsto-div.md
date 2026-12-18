# Limit of a quotient in a group with zero

Let $G$ be a group with an absorbing zero adjoined, with $0^{-1}=0$ and
$x/y=xy^{-1}$. Give $G$ a topology in which multiplication is jointly continuous
and inversion is continuous at every nonzero element. Let $\mathcal F$ be any
filter on a set $I$, including the improper filter, and $f,g:I\to G$.
If $f$ tends to $a\in G$ and $g$ tends to $b\in G$ along $\mathcal F$, with
$b\ne0$, then $i\mapsto f(i)/g(i)$ tends to $a/b$ along $\mathcal F$.
The denominator may vanish at individual indices; there the quotient is zero.

## Sources

- Mathlib, [`Filter.Tendsto.div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupWithZero.lean#L189 "Filter.Tendsto.div") (v4.36.0).
