# Cai–Fürer–Immerman theorem: IFP+C does not capture PTIME and k-WL fails to distinguish graphs

Fixed-point logic with counting ($\mathsf{IFP}+\mathsf{C}$) is strictly weaker than $\mathsf{PTIME}$ on unordered finite graphs, and the $k$-dimensional Weisfeiler–Leman algorithm requires linear dimension $k = \Omega(n)$ to distinguish some pairs of non-isomorphic $n$-vertex graphs.

**Theorem (Cai, Fürer, and Immerman, 1992).** There exists a constant $c > 0$ and a family of pairs of non-isomorphic $3$-regular finite graphs $(G_n, H_n)$ on $O(n)$ vertices such that:

1. $G_n$ and $H_n$ are indistinguishable by the $k$-dimensional Weisfeiler–Leman algorithm (equivalently, agree on all sentences of the $(k+1)$-variable infinitary counting logic $C^{k+1}_{\infty\omega}$) for all $k \le c n$.
2. There is a polynomial-time decidable isomorphism-invariant graph property (distinguishing the untwisted CFI graphs $G_n$ from the twisted CFI graphs $H_n$) that is not definable in inflationary fixed-point logic with counting $\mathsf{IFP} + \mathsf{C}$.

Hence $\mathsf{IFP} + \mathsf{C} \subsetneq \mathsf{PTIME}$ on finite graphs.

## Depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)
- [Weisfeiler–Leman equivalence](../../complexity-classes/weisfeiler-leman-complexity/equivalent.md)
- [Immerman-Vardi: FO + least fixed point is P on ordered structures](../immerman-vardi-theorem/immerman-vardi.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)
- [Weisfeiler–Leman equivalence](../../complexity-classes/weisfeiler-leman-complexity/equivalent.md)

## Expansion

Define the bijective $k$-pebble game characterizing $C^k_{\infty\omega}$ equivalence and its equivalence with $(k-1)$-dimensional Weisfeiler–Leman refinement. Construct the Cai–Fürer–Immerman gadget graphs $X(G)$ and twisted gadgets $\tilde{X}(G)$ over a base $3$-regular graph $G$ of linear treewidth / separator size $\Omega(n)$. Prove: (1) $X(G) \not\cong \tilde{X}(G)$ via a global parity invariant (detectable in $\mathsf{PTIME}$); (2) Duplicator has a winning strategy in the bijective $k$-pebble game whenever $G$ has no balanced separator of size $\le k$ (pushing the twist around the complement of the pebbled vertices); and (3) every $(\mathsf{IFP}+\mathsf{C})$-sentence embeds into $C^k_{\infty\omega}$ for a fixed $k$, yielding $\mathsf{IFP}+\mathsf{C} \subsetneq \mathsf{PTIME}$.

## Sources

- J.-Y. Cai, M. Fürer, and N. Immerman, "An optimal lower bound on the number of variables for graph identification", *Combinatorica* 12(4) (1992), 389–410 (conference version: *FOCS 1989*, 612–617).
