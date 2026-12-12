# Finitely many combinatorial changes along an analytic motion

Let $m\ge 1$ and $N\ge 1$. Let $c(t)=(c_1(t),\ldots,c_N(t))$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive radii $r_1,\ldots,r_N$ as the power weights.

**Theorem.** The set of times $t\in[0,1]$ at which the [combinatorial type](combinatorial-type-of-a-labeled-power-diagram.md) of the labeled power diagram of $c(t)$ differs from its value on a punctured neighbourhood of $t$ is finite. Equivalently, $[0,1]$ is the union of finitely many points and finitely many open intervals on each of which the combinatorial type is constant.

## Depends on

- [Combinatorial type of a labeled power diagram](combinatorial-type-of-a-labeled-power-diagram.md).
- [Faces of a power cell](faces-of-a-power-cell.md).

## Proof sketch

For each site $i$, each sign and each label set $S$, the face $C_i^{\pm}(c(t))\cap\bigcap_{j\in S}H_{ij}(c(t))$ is cut out by linear inequalities and equations whose coefficients are polynomials in the centers, hence real-analytic in $t$. Its dimension is determined by which of the finitely many determinants and feasibility conditions built from those coefficients vanish, and each such condition is a real-analytic function of $t$. A real-analytic function on $[0,1]$ either vanishes identically or has finitely many zeros, so each condition changes sign or vanishes at finitely many times unless it is identically degenerate, in which case it contributes no change at all. There are finitely many conditions, so finitely many times carry a change.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "Those values of $t$, where the combinatorial type of $C_i$ and $\bar C_i$ changes depends on a polynomial condition on the vertices of the Voronoi regions. Thus, in the interval $[0,1]$, there are only a finite number of values of $t$, where the combinatorial type changes."

## Remarks

The source's claims beyond the statement above. The paper adds, in the same paragraph, that a pair of centers equal at infinitely many times is equal at all of them and may be identified: "If, for $i\neq j$ and for infinitely many values of $t$ in the interval $[0,1]$, $p_i(t)=p_j(t)$, then they are the same point for all $t$, and those points may be identified." The statement above assumes the centers pairwise distinct instead, as the pages of this folder do.
