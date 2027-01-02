# Real-time cellular automaton

Let $M = \langle S, F, A, B, \#, b_l, b_r, \delta\rangle$ be a cellular automaton
(see [Cellular automaton with communication functions](cellular-automaton-with-communication-functions.md)).
Fix either run, two-way or one-way, and write $c_j(i)$ for the state of cell $i$ at time $j$ on
the word $w$ (see [Computation of a cellular automaton](computation-of-a-cellular-automaton-with-communication-functions.md)).
The accepted language $L(M)$ in this run consists of those words $w$ over $S$ that are nonempty,
use only input symbols ($w \in A^+$), and satisfy $c_j(1) \in F$ for some $j \ge 0$, including time $0$.

For $t : \mathbb N \to \mathbb N$, time complexity $t$ in that run means that $t(n) \ge n$ for
every $n$ and that for every $w \in L(M)$ there is such a $j \le t(|w|)$, where $|w|$ is the
length of $w$.

A cellular automaton $M$ works in real time in a given run,
the two-way run or the one-way run (whose leftmost cell never receives $\#$ from the left), if it
has time complexity $t(n) = n$ in that run: every word $w \in L(M)$, the language accepted in that
run, is accepted within $|w|$ steps, that is, $c_j(1) \in F$ for some $j \le |w|$.

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, pp. 164–165 (acceptance, time complexity and real time). Counting time $0$ for acceptance is this definition's convention.
