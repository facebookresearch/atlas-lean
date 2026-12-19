# Approximations are monotone in their index

In $\mathbf{CommACT}_\omega$, negative approximations grow and positive approximations shrink as the index grows.

**Lemma (Kuznetsov, after Palka).** For all formulas $B$ and $C$ of [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) and all $k \leq n$ in $\mathbb{N}$, the sequents $N_k(C) \vdash N_n(C)$ and $P_n(B) \vdash P_k(B)$ are derivable in $\mathbf{CommACT}_\omega$, where $N_k$, $N_n$, $P_k$ and $P_n$ are the maps of [approximations of a sequent](approximations-of-a-sequent.md).

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)
- [Approximations of a sequent](approximations-of-a-sequent.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 4 (p. 7), with $n = \max\{m, k\}$, the source cuts with the sequents $N_k(C_j) \vdash N_n(C_j)$ for each $C_j$ in $\Pi'$, $(N_k(A))^m \vdash N_n(A)^*$ and $P_n(B) \vdash P_k(B)$, and takes them to be derivable by [18, Lemma 4.4], where [18] is E. Palka, *An infinitary sequent system for the equational theory of ∗-continuous action lattices*, Fundamenta Informaticae 78(2):295–309, 2007. The page states the first and the third of these sequents.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, proof of Theorem 4, Case 1, p. 7.
