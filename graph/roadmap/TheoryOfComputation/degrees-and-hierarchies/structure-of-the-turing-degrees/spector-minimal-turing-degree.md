# Spector's minimal degree theorem

There is a minimal Turing degree: a noncomputable degree with no degree strictly between it and the degree of the computable sets.

**Theorem (Spector, 1956).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. There is a degree $\mathbf{m} > \mathbf{0}$ such that there is no degree $\mathbf{c}$ with $\mathbf{0} < \mathbf{c} < \mathbf{m}$.

## Expansion

One builds a decreasing sequence of computable perfect binary trees $T_0 \supseteq T_1 \supseteq \cdots$ (a perfect tree is a map from binary strings to binary strings preserving strict extension and incompatibility; its paths are the sequences extending images of initial segments of some infinite sequence), arranging that the root (the image of the empty string) of $T_{e+1}$ properly extends that of $T_e$. The intersection of the sets of paths is then a single sequence $M$, the union of these roots; $M$ is a path of every $T_e$, and its degree is the minimal degree. At stage $e$, given $T_e$, either there is a computable subtree on which $\Phi_e$ is not total or not $e$-splitting, or $T_e$ has an $e$-splitting subtree (one where incompatible paths give incompatible $\Phi_e$-values). In the first case every path $X$ of $T_{e+1}$, in particular $M$, has $\Phi_e^X$ either partial or computable; in the second, every path $X$ of the $e$-splitting tree $T_{e+1}$ satisfies $X \le_T \Phi_e^X$ when $\Phi_e^X$ is total, by searching the splitting tree for the branch compatible with $\Phi_e^X$. Hence every degree below $\deg(M)$ is $\mathbf{0}$ or $\deg(M)$. Diagonalization against computable sets is done by passing to subtrees avoiding each $\varphi_e$. This is Sacks forcing with perfect trees. Each choice of $T_{e+1}$ answers a question about the existence of computable subtrees with given splitting properties, so the construction is computable in $\emptyset''$ and yields a minimal degree below $\mathbf{0}''$. Granularity: the existence statement on this page is also implied by Sacks's theorem that some minimal degree lies below $\mathbf{0}'$, which this graph records on a separate page whose proof builds on the present perfect-tree lemmas; the present node records Spector's original theorem and its perfect-tree method rather than an independent second coverage of the stronger result.

Key unstated prerequisites needed before this node is ready for formalization:

- Perfect computable binary trees and their paths
- $e$-splitting subtrees and the computation lemmas for them
- Forcing with perfect trees (Spector–Sacks forcing)

## Depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)

## Proof depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)

## Sources

- C. Spector, "On degrees of recursive unsolvability", *Annals of Mathematics* (2) 64 (1956), 581–592, [https://doi.org/10.2307/1969604](https://doi.org/10.2307/1969604) (minimal degree theorem).
