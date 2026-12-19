# Optimality of divisor apportionments

Let $s$ be a signpost sequence, let $v$ be a vector
of nonnegative weights, not all zero, on a finite set of parties, and let $h$ be a house size
satisfying the house size assumption: when $s(1) = 0$, $h$ is at least the number of parties of
positive weight. A seat vector $x$ gives $x_j \in \mathbb{N}$ seats to each party $j$. It is
feasible when $\sum_j x_j = h$, every party with a seat has positive weight, and, when
$s(1) = 0$, every party of positive weight has a seat. The apportionment set $A_v(h)$ consists of
the seat vectors $x$ with $\sum_j x_j = h$ for which some multiplier $\mu > 0$ has $x_j = 0$ for
every party $j$ with $v_j = 0$ and $s(x_j) \le \mu v_j \le s(x_j + 1)$ for every other party $j$.
The max–min inequality for $x$ is
$\max_{j : v_j > 0} s(x_j)/v_j \le \min_{k : v_k > 0} s(x_k + 1)/v_k$, that is,
$s(x_j)/v_j \le s(x_k + 1)/v_k$ for all parties $j$ and $k$ of positive weight. The goal function
is $F_v(x) = \prod_{j : v_j > 0} \prod_{n \le x_j,\ s(n) > 0} s(n)/v_j$, the inner product running
over the natural numbers $n \le x_j$ with $s(n) > 0$, and an empty product being $1$. Then:

1. for every feasible seat vector $x$, the following are equivalent: $x$ lies in $A_v(h)$; $x$
   satisfies the max–min inequality; and $x$ minimizes $F_v$ over all feasible seat vectors;
2. $A_v(h)$ is the set of feasible seat vectors that minimize $F_v$ over all feasible seat
   vectors;
3. $A_v(h)$ is nonempty.

## Sources

- Theorem 5.1 of N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184, Section 5 (the version read: the published version, deposited on F. Pukelsheim's University of Augsburg page), which is stated there for signpost sequences, nonnegative weights that are not all zero and house sizes with the house size assumption of Section 3, with parts 2 and 3 from the paragraph after its proof.
