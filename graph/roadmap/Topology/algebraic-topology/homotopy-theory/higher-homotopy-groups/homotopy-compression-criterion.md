# Compression criterion: a map (D^n, S^{n−1}, s_0) → (X, A, x_0) represents zero in π_n(X, A, x_0) iff it is homotopic rel S^{n−1} to a map into A

Let $X$ be a topological space, $A \subseteq X$ a subspace, $x_0 \in A$ and $n \ge 1$. Let $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$ be a map of triples. Then $[f] = 0$ in $\pi_n(X, A, x_0)$ if and only if $f$ is homotopic relative to $S^{n-1}$ to a continuous map $g\colon D^n \to X$ with $g(D^n) \subseteq A$.

## Depends on

- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Expansion

Hatcher proves it as follows (Section 4.1, p. 343; its mathematics typeset here): "For if we have such a homotopy to a map $g$, then $[f] = [g]$ in $\pi_n(X, A, x_0)$, and $[g] = 0$ via the homotopy obtained by composing $g$ with a deformation retraction of $D^n$ onto $s_0$. Conversely, if $[f] = 0$ via a homotopy $F\colon D^n \times I \to X$, then by restricting $F$ to a family of $n$ disks in $D^n \times I$ starting with $D^n \times \{0\}$ and ending with the disk $D^n \times \{1\} \cup S^{n-1} \times I$, all the disks in the family having the same boundary, then we get a homotopy from $f$ to a map into $A$, stationary on $S^{n-1}$."

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 4.1, p. 343 (the compression criterion and its proof); read in the author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>.
