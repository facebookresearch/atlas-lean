# Adding boxes in distinct rows for an exterior-power tensor product

Let $V=\mathbb C^n$ be the defining module of $\mathrm{GL}_n(\mathbb C)$, with $n\ge 1$. For a partition $\lambda$ of length at most $n$, write $L_\lambda$ for the corresponding irreducible polynomial representation. For every integer $m\ge 0$,

$$L_\lambda\otimes\bigwedge^m V\ \cong\ \bigoplus_{\mu} L_\mu.$$

The sum contains one copy for each partition $\mu$ of length at most $n$ obtained from $\lambda$ by adding $m$ boxes in distinct rows.

## Expansion

Prove that $s_\lambda e_m=\sum_\mu s_\mu$, the sum over the partitions $\mu$ such that $\mu/\lambda$ is a [vertical $m$-strip](vertical-strip.md) (Okada, (2.1), with the homomorphism $\pi$ of §2.2).

Prove that the character of $\bigwedge^m V$ is the elementary symmetric polynomial $e_m$.

Prove that the character of a tensor product of finite-dimensional polynomial representations is the product of their characters.

Prove that finite-dimensional polynomial representations of $\mathrm{GL}_n(\mathbb C)$ with the same character are isomorphic (Etingof et al., Theorem 4.66(i)).

Prove that Okada's $V_\lambda$, whose character is $S_\lambda=\pi(s_\lambda)$, is isomorphic to $L_\lambda(V)$ (Okada, §2.2).

Define $\bigwedge^0 V$, the exterior power of degree zero, which the statement includes.

## Depends on

- [Std Rep](../../../GroupTheory/linear-groups/general-linear-groups/std-rep.md)
- [Positive exterior powers of the defining representation](exterior-powers.md)
- [Exterior Power Functor](../../../Algebra/not-yet-classified/exterior-power/exterior-power-functor.md)
- [Schur–Weyl decomposition of a tensor power](../schur-weyl-duality/tensor-space-decomposition.md)
- [The Schur functor attached to a symmetric-group representation](../schur-weyl-duality/schur-functor.md)
- [Vertical strips of partitions](vertical-strip.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Ferrers board of a partition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/max-rook-numbers-of-partitions/partition-ferrers-board.md)

## Proof depends on

- [Schur modules: vanishing and the Weyl character formula](../schur-weyl-duality/weyl-character-formula.md)

## Sources

- S. Okada, [*Pieri Rules for Classical Groups and Equinumeration between Generalized Oscillating Tableaux and Semistandard Tableaux*](https://arxiv.org/pdf/1606.02375v1), §2.1, p. 3 (vertical strip), and §2.2, Proposition 2.1, (2.1), right-hand formula, p. 4.
- S. Okada, *Pieri rules for classical groups and equinumeration between generalized oscillating tableaux and semistandard tableaux*, Electron. J. Combin. 23(4) (2016), Paper P4.43, doi:10.37236/6214.
