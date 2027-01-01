# Space and time complexity
- [Log-space many-one reductions are transitive](log-space-many-one-reductions-are-transitive.md)

Use the configuration graph below in two ways. For [PSPACE ⊆ EXP](../containments-between-time-and-space-classes/pspace-subset-exp.md), count the distinct configurations a halting deterministic computation can visit. For [Savitch’s theorem](../savitch.md), ask whether an accepting configuration is reachable along some branch of a nondeterministic computation.

- [Configurations of a multi-tape Turing machine](configuration.md)
- [Work-tape cells used by a configuration](uses-at-most.md)
- [Vertices of a configuration graph](vertex.md)
- [Configuration graph at a given space bound](config-graph.md)
- [Start configuration](start-configuration.md)
- [Accepting configuration](accept-configuration.md)
- [Branching bound of a transition relation](branching-bound.md)
- [Finiteness of the branching bound](branching-bound-ne-top.md)
- [Out-degree bound for a nondeterministic machine](encard-adj-le-branching-bound.md)
- [Out-degree bound for a deterministic machine](encard-adj-le-one.md)
- [Halted vertices have out-degree zero](encard-adj-eq-zero-of-halted.md)
- [Reachable vertices of out-degree zero are halted](state-eq-none-of-encard-adj-eq-zero.md)
- [Number of configurations within a space bound](exists-encard-vertex-le.md)
- [Acceptance by reachability of a single configuration](exists-single-accept-configuration.md)
- [Bit encodings of vertices and a space-bounded edge test](exists-bit-encoding-config-graph.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2 (space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. The page includes unreachable bounded configurations and uses a minimum encoding scale of one to cover inputs of length zero or one.
