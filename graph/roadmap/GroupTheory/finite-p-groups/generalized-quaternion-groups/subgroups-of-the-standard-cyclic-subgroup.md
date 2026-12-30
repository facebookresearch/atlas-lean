# Subgroups of the standard cyclic subgroup of a generalized quaternion group

Let $n\ge 3$ be an integer, and let $x$ be the standard generator of order $2^{n-1}$ in the generalized quaternion group $Q_{2^n}$. The subgroups of $\langle x\rangle$ are exactly $\langle x^d\rangle$ for positive divisors $d$ of $2^{n-1}$, with one such divisor for each subgroup. The choices $d=1$ and $d=2^{n-1}$ give the whole cyclic subgroup and the trivial subgroup, respectively.

## Depends on

- [Generalized quaternion group](../is-generalized-quaternion.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)

## Remarks

Let $H\le\langle x\rangle$. There is a least positive integer $d$ with $x^d\in H$, since $x^{2^{n-1}}=1\in H$. If $x^a\in H$ for an integer $a$, write $a=qd+s$ with integers $q,s$ and $0\le s<d$. Then $x^s=x^a(x^d)^{-q}\in H$, so minimality gives $s=0$. Applying this to $a=2^{n-1}$ shows that $d$ divides $2^{n-1}$. Applying it to all powers in $H$ gives $H=\langle x^d\rangle$. Conversely, if $d$ divides $2^{n-1}$, every integer exponent representing an element of $\langle x^d\rangle$ is a multiple of $d$: it is congruent to a multiple of $d$ modulo $2^{n-1}$. Thus $d$ is recovered as the least positive exponent for that subgroup.

## Sources

- Keith Conrad, [*Generalized quaternions*](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf), undated expository notes, §3, Theorem 3.2(1), p. 2, and §5, Theorem 5.8(1) and its proof, pp. 11–12, specialized to the groups of order $2^n$.
