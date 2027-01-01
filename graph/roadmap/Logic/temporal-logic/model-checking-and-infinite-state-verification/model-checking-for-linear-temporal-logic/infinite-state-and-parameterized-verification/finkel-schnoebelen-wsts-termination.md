# Finkel–Schnoebelen termination and boundedness for WSTS

For finitely branching well-structured transition systems with transitive compatibility, computable successors and decidable ordering, termination is decidable; with strict compatibility and a partial order, boundedness is decidable too.

**Theorem (Finkel and Schnoebelen, 2001).** Let $(S, \to, \le)$ be a transition system with a well-quasi-order $\le$ on $S$, finitely branching, with computable successor sets and decidable $\le$. Following Finkel and Schnoebelen, $\le$ is (i) *compatible* if $s_1 \le t_1$ and $s_1 \to s_2$ imply $t_1 \to^* t_2$ for some $t_2 \ge s_2$; (ii) *transitively compatible* if $s_1 \le t_1$ and $s_1 \to s_2$ imply $t_1 \to^+ t_2$ for some $t_2 \ge s_2$, that is, by a nonempty sequence of steps (one-step compatibility, $t_1 \to t_2$, is a stronger special case); and (iii) *strictly compatible*, when $\le$ is a partial order, if moreover $s_1 < t_1$ and $s_1 \to s_2$ imply $t_1 \to^+ t_2$ for some $t_2 > s_2$. If $\le$ is transitively compatible, then termination (whether every run from a given initial state is finite) is decidable. If $\le$ is a decidable partial order that is strictly compatible, then boundedness (whether the set of states reachable from a given initial state is finite) is decidable.

## Expansion

The reduced reachability tree is built from the initial state by expanding nodes and stopping at any node whose label dominates the label of an ancestor; it is finitely branching, and an infinite branch would contain an infinite sequence without domination, contradicting the well-quasi-order property, so by König's lemma the tree is finite and computable. Under transitive compatibility, some run is infinite iff the tree has a leaf whose label dominates the label of a proper ancestor: the path from the ancestor to the leaf can be repeated, each repetition simulated by a nonempty sequence of steps, which yields an infinite run. Under strict compatibility, the reachability set is infinite iff some leaf strictly dominates an ancestor, since then the repetitions produce a strictly increasing sequence of reachable states.

Key unstated prerequisites needed before this node is ready for formalization:

- König's lemma for finitely branching trees
- Reduced reachability trees and their finiteness under well-quasi-orders
- Pumping arguments under transitive and strict compatibility

## Depends on

- [Well-structured transition systems](../../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)

## Proof depends on

- [Well-structured transition systems](../../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)
- [König's lemma for finitely branching graphs](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- A. Finkel and Ph. Schnoebelen, "Well-structured transition systems everywhere!", Theoretical Computer Science 256(1–2) (2001), 63–92, [doi:10.1016/S0304-3975(00)00102-X](https://doi.org/10.1016/S0304-3975%2800%2900102-X) (decidability of termination and of boundedness).
