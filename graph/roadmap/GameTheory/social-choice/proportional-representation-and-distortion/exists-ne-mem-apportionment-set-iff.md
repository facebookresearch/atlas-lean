# When the divisor apportionment is not unique

Let $s$ be a signpost sequence, let $v$ be a
vector of nonnegative weights, not all zero, on a finite set of parties, and let $h$ be a house
size satisfying the house size assumption: when $s(1) = 0$, $h$ is at least the number of parties
of positive weight. The apportionment set $A_v(h)$ consists of the seat vectors $y$, giving
$y_j \in \mathbb{N}$ seats to each party $j$, with $\sum_j y_j = h$ for which some multiplier
$\mu > 0$ has $y_j = 0$ for every party $j$ with $v_j = 0$ and $s(y_j) \le \mu v_j \le s(y_j + 1)$
for every other party $j$. Let $x$ lie in $A_v(h)$. Then some member of $A_v(h)$ other than $x$
exists if and only if the max–min inequality for $x$ holds with equality:
$\max_{j : v_j > 0} s(x_j)/v_j = \min_{j : v_j > 0} s(x_j + 1)/v_j$, the maximum and the minimum
running over the parties of positive weight. The house size assumption holds for every house size
$h$ for which $A_v(h)$ has a member, and the proof does not use it.

## Sources

- Corollary 5.2 of N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184, Section 5 (the version read: the published version, deposited on F. Pukelsheim's University of Augsburg page), which is stated there for signpost sequences, nonnegative weights that are not all zero and house sizes with the house size assumption of Section 3.
