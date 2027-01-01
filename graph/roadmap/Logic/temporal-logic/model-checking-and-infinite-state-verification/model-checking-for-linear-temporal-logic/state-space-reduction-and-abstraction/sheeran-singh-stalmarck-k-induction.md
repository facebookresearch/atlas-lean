# Sheeran–Singh–Stålmarck k-induction with path constraints

k-induction with a base case over all initial paths up to length k and a loop-free inductive step is sound and complete for safety of finite transition systems: it succeeds once k reaches the recurrence diameter whenever the property holds.

**Theorem (Sheeran, Singh and Stålmarck, 2000).** Let $(S, I, T)$ be a finite transition system with initial states $I \subseteq S$ and transition relation $T \subseteq S \times S$, not necessarily total, and $P \subseteq S$ a safety property. A path of length $\ell$ is a sequence $s_0 \cdots s_\ell$ with $(s_i, s_{i+1}) \in T$; it is loop-free if its states are pairwise distinct. The *recurrence diameter* $\mathrm{rd}$ is the maximal length of a loop-free path ($\mathrm{rd} = 0$ if $T = \emptyset$; if $S = \emptyset$ everything below holds vacuously). For $k \ge 0$ consider: the base case $\mathrm{Base}(k)$, that for every $\ell \le k$ and every path $s_0 \cdots s_\ell$ with $s_0 \in I$, all states $s_0, \dots, s_\ell$ lie in $P$; and the step case $\mathrm{Step}(k)$, that every loop-free path $s_0 \cdots s_{k+1}$ with $s_0, \dots, s_k \in P$ has $s_{k+1} \in P$. If $\mathrm{Base}(k)$ and $\mathrm{Step}(k)$ hold for some $k$, then every reachable state lies in $P$. Conversely, if every reachable state lies in $P$, then both hold for $k = \mathrm{rd}$.

## Expansion

The base case quantifies over all initial paths of length at most $k$, not only those of length exactly $k$: otherwise a system with $S = I = \{s\}$, $T = \emptyset$, $P = \emptyset$ and $k = 1$ would pass both checks vacuously although its initial state is unsafe. Soundness: suppose some reachable state is outside $P$ and take a shortest path from $I$ to such a state; it is loop-free and all its states but the last lie in $P$. If its length is at most $k$, it contradicts $\mathrm{Base}(k)$; otherwise its last $k + 2$ states form a loop-free path to which $\mathrm{Step}(k)$ applies, a contradiction. Completeness: for $k = \mathrm{rd}$ there is no loop-free path of length $k + 1$, so $\mathrm{Step}(k)$ is vacuous, while $\mathrm{Base}(k)$ holds since all states on initial paths are reachable. Both checks are encoded as propositional satisfiability problems.

Key unstated prerequisites needed before this node is ready for formalization:

- Paths, loop-free paths and the recurrence diameter of a finite transition system
- Shortest counterexample paths are loop-free
- Propositional encodings of bounded path conditions

## Depends on

None.

## Proof depends on

- [k-induction over finite runs](../../../../../ComputerScience/process-calculi/k-induction-for-labelled-transition-systems/k-induction-finite-run.md)

## Sources

- M. Sheeran, S. Singh and G. Stålmarck, "Checking safety properties using induction and a SAT-solver", in *Formal Methods in Computer-Aided Design (FMCAD 2000)*, Lecture Notes in Computer Science 1954, Springer (2000), 127–144, [doi:10.1007/3-540-40922-X_8](https://doi.org/10.1007/3-540-40922-X_8) (soundness and completeness of induction with path constraints).
