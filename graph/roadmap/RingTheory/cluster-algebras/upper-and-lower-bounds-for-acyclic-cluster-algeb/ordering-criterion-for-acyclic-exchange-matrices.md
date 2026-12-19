# Ordering criterion for acyclic exchange matrices

**Lemma (Berenstein–Fomin–Zelevinsky, §5, p. 28).** Let $B=(b_{ij})$ be a sign-skew-symmetric integer matrix of size $n$, and draw an arrow $i\to j$ when $b_{ij}>0$. This graph has no directed cycle if and only if there is a permutation $\sigma$ of $1,\ldots,n$ such that

$$
b_{\sigma(i),\sigma(j)}\ge 0\qquad\text{whenever }i>j.
$$

## Depends on

- [Acyclicity of a seed from its exchange matrix](acyclic-seed.md)

## Proof

By sign-skew-symmetry, the displayed inequalities say exactly that no arrow goes from an earlier to a later vertex in the order $\sigma(1),\ldots,\sigma(n)$. Indeed, a positive entry above the diagonal in the relabeled matrix is paired with a negative entry below it. There are no loops because the diagonal entries are zero.

If the graph is acyclic, put $u$ before $v$ in a partial order whenever there is a directed path from $v$ to $u$ with $u\ne v$. A linear extension of this partial order puts the head of each arrow before its tail, giving the required permutation. Conversely, if such a permutation exists, each arrow strictly decreases the position in the order, so a directed cycle cannot return to its starting vertex.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.4, Definition 1.14 and the preceding paragraph, p. 6, for the arrow convention; §5, opening paragraph, p. 28, for the criterion and the linear-extension argument. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
