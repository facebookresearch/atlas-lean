# Cai–Fürer–Immerman theorem: IFP+C does not capture PTIME and k-WL fails to distinguish graphs

Fixed-point logic with counting ($\mathsf{IFP}+\mathsf{C}$) is strictly weaker than $\mathsf{PTIME}$ on unordered finite graphs, and the $k$-dimensional Weisfeiler–Leman algorithm requires linear dimension $k = \Omega(n)$ to distinguish some pairs of non-isomorphic $n$-vertex graphs.

**Theorem (Cai, Fürer, and Immerman, 1992, Lemma 6.2, Corollary 6.5, and Corollary 7.1).** There exists a constant $c > 0$ and a family of pairs of non-isomorphic vertex-colored $3$-regular finite graphs $(G_n, H_n)$ on $O(n)$ vertices with color classes of size at most $4$ such that:

1. $G_n$ and $H_n$ are indistinguishable by the $k$-dimensional Weisfeiler–Leman algorithm on colored graphs (equivalently, agree on all sentences of the $(k+1)$-variable infinitary counting logic $C^{k+1}_{\infty\omega}$ with unary color predicates) for all $k \le c n$.
2. There is a polynomial-time decidable isomorphism-invariant property of vertex-colored $3$-regular graphs (distinguishing the untwisted CFI graphs $G_n$ from the twisted CFI graphs $H_n$ via the color-class pairing parity) that is not definable in inflationary fixed-point logic with counting $\mathsf{IFP} + \mathsf{C}$.

Hence $\mathsf{IFP} + \mathsf{C} \subsetneq \mathsf{PTIME}$ on finite (colored) graphs.

## Depends on

- [Polynomial time on multi-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for colored $k$-dimensional Weisfeiler–Leman refinement, inflationary fixed-point logic with counting ($\mathsf{IFP} + \mathsf{C}$), the $(k+1)$-variable infinitary counting logic $C^{k+1}_{\infty\omega}$ on vertex-colored graphs, and the $s$-pebble ($s = k + 1$) counting/bijective game characterization of $C^s_{\infty\omega}$-equivalence and $k$-WL refinement. Construct the vertex-colored Cai–Fürer–Immerman $3$-regular gadget graphs $X(G)$ and twisted gadgets $\tilde{X}(G)$ (with color classes of size $4$) over a base $3$-regular graph $G$ whose every balanced separator has size $\ge s + 1 = k + 2$ (Lemma 6.2 and Theorem 6.4). Prove: (1) $X(G) \not\cong \tilde{X}(G)$ via a global parity invariant on the supplied color-class pairings decidable in $\mathsf{PTIME}$ (Corollary 7.1); (2) Duplicator wins the $s$-variable ($s = k + 1$) counting pebble game whenever every balanced separator of $G$ has size at least $s + 1 = k + 2$ (Theorem 6.4 and Corollary 6.5, pushing the twist around the complement of the pebbled vertices); and (3) every $(\mathsf{IFP}+\mathsf{C})$-sentence embeds into $C^m_{\infty\omega}$ for a fixed $m$, yielding $\mathsf{IFP}+\mathsf{C} \subsetneq \mathsf{PTIME}$.

## Background

- [Weisfeiler–Leman equivalence](../../../complexity-classes/weisfeiler-leman-complexity/equivalent.md): the uncolored simple-graph WL equivalence (CFI's cubic gadget construction uses vertex-colored graphs with color classes of size $4$).

## Sources

- J.-Y. Cai, M. Fürer, and N. Immerman, "An optimal lower bound on the number of variables for graph identification", *Combinatorica* 12(4) (1992), 389–410, Lemma 6.2, Theorem 6.4, Corollary 6.5, and Corollary 7.1 (conference version: *FOCS 1989*, 612–617).
