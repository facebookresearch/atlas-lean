# Compression criterion: a map (D^n, S^{n−1}, s_0) → (X, A, x_0) represents zero in π_n(X, A, x_0) iff it is homotopic rel S^{n−1} to a map into A

Let $X$ be a topological space, $A \subseteq X$ a subspace, $x_0 \in A$ and $n \ge 1$. Let $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$ be a map of triples. Then $[f] = 0$ in $\pi_n(X, A, x_0)$ if and only if $f$ is homotopic relative to $S^{n-1}$ to a continuous map $g\colon D^n \to X$ with $g(D^n) \subseteq A$.

## Proof sketch

Suppose $f \simeq g$ rel $S^{n-1}$ with $g(D^n) \subseteq A$. That homotopy passes through maps of triples. By contractibility of $D^n$, the straight-line contraction $r_t(x) = (1-t)x + t s_0$ fixes $s_0$, and $g \circ r_t$ is a homotopy of triples from $g$ to the constant map, since it stays in $A$. Hence $[f] = 0$. Conversely, let $F\colon D^n \times I \to X$ be a homotopy of triples from $f$ to the constant map at $x_0$. Restrict $F$ to a continuous family of $n$-disks in $D^n \times I$, all with boundary $S^{n-1} \times \{0\}$, running from $D^n \times \{0\}$ to $D^n \times \{1\} \cup S^{n-1} \times I$. This is a homotopy rel $S^{n-1}$ from $f$ to a map into $A$.

## Expansion

A good expansion of this node links each result it uses: Homotopy relative to a subset $A$: a homotopy $H\colon X \times [0,1] \to Y$ between continuous maps of topological spaces with $H(a,t) = H(a,0)$ for all $a \in A$ and $t \in [0,1]$; The closed unit disc $D^n$ is contractible: for any point $s_0 \in D^n$ the straight-line homotopy $r_t(x) = (1-t)x + t s_0$ contracts $D^n$ to $s_0$ while fixing $s_0$.

## Depends on

- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
