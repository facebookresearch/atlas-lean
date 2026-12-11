# Necklace densities as real power sums

Let $T$ be a tournament on $n\ge 1$ vertices, and fix one of the two-rooted digraphs $F_i^\dagger$ in the [symmetrized necklace construction](symmetrized-necklace-digraphs.md). There are $n$ real numbers $\lambda_1,\ldots,\lambda_n$, independent of the necklace length, such that for every integer $\ell\ge 3$,

$$
t(D_{\ell,F_i^\dagger},T)=\sum_{j=1}^n\lambda_j^\ell.
$$

Here $t(D,T)$ counts arc-preserving maps from $D$ to $T$, divided by $n^{|V(D)|}$.

## Proof sketch

For $a,b\in V(T)$, let $M_{ab}$ be the proportion of maps of the nonroot vertices into $T$ that preserve all arcs when the two roots map to $a,b$, respectively. The root-swapping symmetry gives $M_{ab}=M_{ba}$. Condition on the images $a_1,\ldots,a_\ell$ of the cyclically ordered necklace vertices. The remaining vertices of different beads are disjoint, so their conditional densities multiply. Averaging over all $n^\ell$ choices gives

$$
\frac{1}{n^\ell}\sum_{a_1,\ldots,a_\ell}M_{a_1a_2}\cdots M_{a_\ell a_1}
=\operatorname{tr}\bigl((M/n)^\ell\bigr).
$$

Thus the $\lambda_j$ are the eigenvalues, with multiplicities, of the real symmetric matrix $M/n$. The division by $n$ comes from averaging the image of each necklace vertex; $M$ itself contains the conditional densities, not those averaged entries.

## Depends on

- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §2.1 (conditional density), §4.1.2 (the conditional-density matrix and the necklace power-sum lemma), and §4.3 (cycle counts divided by the host order to the cycle length).
