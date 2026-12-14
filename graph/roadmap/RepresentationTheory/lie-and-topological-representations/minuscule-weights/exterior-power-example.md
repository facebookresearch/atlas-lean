# Adding boxes in distinct rows for an exterior-power tensor product

Let $V=\mathbb C^n$ be the defining module of $\mathrm{GL}_n(\mathbb C)$, with $n\ge 1$. For a partition $\lambda$ of length at most $n$, write $L_\lambda$ for the corresponding irreducible polynomial representation. For every integer $m\ge 0$,

$$L_\lambda\otimes\bigwedge^m V\ \cong\ \bigoplus_{\mu} L_\mu.$$

The sum contains one copy for each partition $\mu$ of length at most $n$ obtained from $\lambda$ by adding $m$ boxes in distinct rows.

## Expansion

To attach, as pages the proof can link: the Pieri rule for Schur functions, $s_\lambda e_m=\sum_\mu s_\mu$ over the partitions $\mu$ with $\mu/\lambda$ a vertical $m$-strip (Okada, (2.1), with the homomorphism $\pi$ of §2.2); the character of $\bigwedge^m V$ as the elementary symmetric polynomial $e_m$; the character of a tensor product as the product of the characters; that characters determine finite-dimensional polynomial representations (Etingof et al., Theorem 4.66(i)); the identification of Okada's $V_\lambda$, whose character is $S_\lambda=\pi(s_\lambda)$, with $L_\lambda(V)$; and the exterior power $\bigwedge^0 V$ of degree zero, which the statement includes.

## Depends on

- [The defining representation of $\mathrm{GL}_n(\mathbb C)$](defining-representation.md)
- [Positive exterior powers of the defining representation](exterior-powers.md)
- [Exterior Power Functor](../../../Algebra/not-yet-classified/exterior-power/exterior-power-functor.md)
- [Schur–Weyl decomposition of a tensor power](../schur-weyl-duality/tensor-space-decomposition.md)
- [The Schur functor attached to a symmetric-group representation](../schur-weyl-duality/schur-functor.md)
- [Vertical strips of partitions](vertical-strip.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Ferrers board of a partition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/max-rook-numbers-of-partitions/partition-ferrers-board.md)

## Proof depends on

- Okada, Proposition 2.1, (2.1), right-hand formula, p. 4.
- [Schur modules: vanishing and the Weyl character formula](../schur-weyl-duality/weyl-character-formula.md), for the character of $L_\lambda(V)$.

## Sources

- S. Okada, [*Pieri Rules for Classical Groups and Equinumeration between Generalized Oscillating Tableaux and Semistandard Tableaux*](https://arxiv.org/pdf/1606.02375v1), §2.1, p. 3 (vertical strip), and §2.2, Proposition 2.1, (2.1), right-hand formula, p. 4.
- S. Okada, *Pieri rules for classical groups and equinumeration between generalized oscillating tableaux and semistandard tableaux*, Electron. J. Combin. 23(4) (2016), Paper P4.43, doi:10.37236/6214.
