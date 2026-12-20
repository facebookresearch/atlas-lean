# Computation of a cellular automaton

Let $M = \langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ be a cellular automaton
(see [Cellular automaton with communication functions](cellular-automaton-with-communication-functions.md))
and $w = a_1 \cdots a_n$ a word over $S$. In each of two runs, the two-way run and the one-way run, the
computation of $M$ on $w$ gives the state $c_t(i)$ of each cell $i \in \{1, \dots, n\}$ at each time
$t \in \mathbb N$:

$$
c_0(i) = a_i, \qquad c_{t+1}(i) = \delta(x_t(i), c_t(i), y_t(i)),
$$

where $x_t(i)$ and $y_t(i)$ are the symbols that cell $i$ receives from the left and from the right at time $t$.
A cell receives what its neighbors send: $x_t(i) = b_r(c_t(i - 1))$ for $i \ge 2$ and
$y_t(i) = b_l(c_t(i + 1))$ for $i \le n - 1$. The rightmost cell receives from the right $\#$ at
time $0$ and $\bot$ afterwards: $y_0(n) = \#$ and $y_t(n) = \bot$ for $t \ge 1$. The leftmost cell
receives from the left, in the two-way run, $\#$ at time $0$ and $\bot$ afterwards, $x_0(1) = \#$
and $x_t(1) = \bot$ for $t \ge 1$, and in the one-way run $\bot$ at every time, $x_t(1) = \bot$
for every $t$. For $n = 1$ the single cell is both the leftmost and the rightmost cell.

The computation also gives states at the indices $i \notin \{1, \dots, n\}$, which are not cells:
cells $1, \dots, n$ never read them. The empty word has no cells. For these extra indices the initial
state is the letter at zero-based position $\max(i-1,0)$ if present, and a fixed choice from $A$
otherwise. The same update uses the left boundary rule only at $i=1$ and the right boundary rule
only at $i=n$; on other sides it uses the neighbor formula with subtraction truncated at zero.

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, pp. 164–165 (configurations, transitions and one-way automata). The two boundaries for a single cell and the extension to arbitrary words over $S$ and all natural indices are conventions of this definition.
