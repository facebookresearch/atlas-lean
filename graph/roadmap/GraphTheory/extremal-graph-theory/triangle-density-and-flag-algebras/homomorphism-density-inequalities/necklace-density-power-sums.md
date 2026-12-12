# Necklace densities as real power sums

Let $T$ be a tournament on $n\ge 1$ vertices, and fix one of the two-rooted digraphs $F_i^\dagger$ in the [symmetrized necklace construction](symmetrized-necklace-digraphs.md). There are $n$ real numbers $\lambda_1,\ldots,\lambda_n$, independent of the necklace length, such that for every integer $\ell\ge 3$,

$$
t(D_{\ell,F_i^\dagger},T)=\sum_{j=1}^n\lambda_j^\ell.
$$

Here $t(D,T)$ counts arc-preserving maps from $D$ to $T$, divided by $n^{|V(D)|}$.

## Proof sketch

Fix the images of the two roots of a bead. Interchanging the two copies used to form the bead swaps the roots, so their conditional homomorphism density is symmetric in the two images. Lemma 4.5 represents the necklace density as a cycle density for this symmetric weighted graph and obtains real power sums for all lengths. The symmetry is that of the bead, not of the tournament's adjacency matrix.

## Depends on

- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §2.1 (conditional density), Definition 4.4 and Lemma 4.5 (the symmetric weighted graph and the power-sum representation).
