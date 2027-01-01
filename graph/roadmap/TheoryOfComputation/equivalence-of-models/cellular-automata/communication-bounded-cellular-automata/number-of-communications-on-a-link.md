# Number of communications on a link

For a cellular automaton $M$ (see [Cellular automaton with communication functions](cellular-automaton-with-communication-functions.md)),
in either of its runs, the two-way run or the one-way run (whose leftmost cell never receives $\#$ from the left),
and a word $w$ over its state set, $\mathrm{com}(i,t)$ counts the steps $j$ with $0 \le j < t$ at
which a communication between cells $i$ and $i+1$ happens. Writing $c_j(i)$ for the state at index
$i$ at time $j$ in that run on $w$ (see [Computation of a cellular automaton](computation-of-a-cellular-automaton-with-communication-functions.md)),
the formula for $i,t \in \mathbb N$ is

$$
\mathrm{com}(i,t)=\bigl|\{j : 0 \le j < t \text{ and } (b_r(c_j(i)) \ne \bot \text{ or } b_l(c_j(i+1)) \ne \bot)\}\bigr|.
$$

Thus even simultaneous messages in both directions count just once. The formula gives a value at
every index, but only $1 \le i < |w|$ describes a link of the input.

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, p. 165 (communications). The extension outside the input links is a convention of this definition.
