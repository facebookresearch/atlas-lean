# Alon's necklace splitting theorem

An opened necklace with $k a_i$ beads of colour $i$, for $t$ colours, can be cut in at most $(k-1)t$ places so that the pieces can be shared among $k$ thieves with exactly $a_i$ beads of colour $i$ each; the same holds for $t$ atomless measures on an interval, and $(k-1)t$ is optimal in the worst case.

**Theorem (Alon, 1987).** Let $k \ge 1$ and $t \ge 1$ be integers.

1. (Discrete version.) Let an opened necklace be a finite string of beads in which, for each $i \in \{1, \dots, t\}$, exactly $k a_i$ beads have colour $i$, where $a_i \ge 1$ are integers. A *$k$-splitting* is a partition of the necklace into $k$ parts, each a union of finitely many non-overlapping intervals of consecutive beads, such that every part contains exactly $a_i$ beads of colour $i$ for every $i$; its *size* is the number of cuts between consecutive beads. Every such necklace has a $k$-splitting of size at most $(k-1)t$.
2. (Continuous version.) Let $\mu_1, \dots, \mu_t$ be continuous (atomless) probability measures on $[0, 1]$. Then there are points $0 = y_0 \le y_1 \le \dots \le y_r \le y_{r+1} = 1$ with $r = (k-1)t$ and a partition of the intervals $[y_l, y_{l+1}]$, $0 \le l \le r$, into $k$ families $F_1, \dots, F_k$ such that $\mu_i\big(\bigcup F_j\big) = 1/k$ for all $1 \le i \le t$ and $1 \le j \le k$. Since the measures are atomless, the shared endpoints of adjacent intervals carry no mass.
3. (Optimality.) The number $(k-1)t$ is best possible in the worst case: if the beads of each colour form a single contiguous block, then every $k$-splitting needs at least $k - 1$ cuts strictly inside each of the $t$ blocks, since each of the $k$ parts must receive $a_i \ge 1$ beads of that colour.

For particular necklaces fewer cuts may suffice; part 3 concerns the maximum over necklaces with $t$ colours. The two-thief necklace and consensus-halving problems as total search problems are stated in [ε-CONSENSUS-HALVING, NECKLACE-SPLITTING and DISCRETE HAM SANDWICH as explicit total search problems](../../../TheoryOfComputation/complexity-classes/tfnp-hierarchies-and-avoidance/pigeonhole-and-modular-tfnp-classes/consensus-halving-necklace-splitting.md); the payload here is the sharp bound for every $k$ and for general atomless measures.

## Expansion

The continuous statement is first proved for *interval $t$-colourings*, where every point of $[0,1]$ gets one of $t$ colours with Lebesgue measurable colour classes, and the measures are the restrictions of length to the colour classes. The case $k = 2$ is due to Goldberg and West, with a short proof by Alon and West from the Borsuk–Ulam theorem; the case $k = 2$ of part 2 is the Hobby–Rice theorem. For an odd prime $k$, Alon applies the $\mathbb Z_k$-equivariant generalization of Borsuk–Ulam due to Bárány, Shlosman and Szűcs to a configuration space of cut positions and assignments of intervals to the $k$ thieves. The theorem for $(t, k)$ and $(t, l)$ implies it for $(t, kl)$, by first splitting into $k$ families and then splitting each family, rearranged into an interval, into $l$ families; this covers all $k$. The discrete version follows by colouring $[0, 1]$ in $kn$ equal segments according to the beads and removing cuts that fall inside a segment by sliding cuts along a cycle of a multigraph on the families, which preserves the captured measures. For general atomless measures, Alon replaces the measures by perturbed measures that sum to length, applies the interval-colouring case after a continuous change of variables, and passes to the limit by compactness.

Key unstated prerequisites needed before this node is ready for formalization:

- The Borsuk–Ulam theorem and the $\mathbb Z_p$-equivariant generalization of Bárány, Shlosman and Szűcs, in the form Alon applies.
- Interval $t$-colourings, $k$-splittings of size $r$, and the reduction $(t, k), (t, l) \Rightarrow (t, kl)$.
- The cycle-sliding argument that moves cuts to bead boundaries, and the compactness argument for general atomless measures.

## Depends on

None.

## Proof depends on

- [Borsuk–Ulam theorem](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/borsuk-ulam.md)

## Sources

- Noga Alon, "Splitting necklaces", Advances in Mathematics 63(3) (1987), 247–253, [https://doi.org/10.1016/0001-8708%2887%2990055-7](https://doi.org/10.1016/0001-8708%2887%2990055-7) (Theorem 1.1 and the optimality remark before it in Section 1; Theorem 1.2; Theorem 2.1 and Propositions 3.1–3.2; Lemma 5.1 and the derivation of Theorem 1.2 in Section 5).
