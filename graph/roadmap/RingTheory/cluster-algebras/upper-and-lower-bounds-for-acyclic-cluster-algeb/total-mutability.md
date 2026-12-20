# Total mutability of a BFZ seed

Let $n\ge 1$ be an integer, let $\mathbb P$ be a torsion-free abelian group written multiplicatively, and let $F$ be a rational function field in $n$ variables over the fraction field of $\mathbb Z[\mathbb P]$. Let $\Sigma=(\mathbf x,\mathbf p,B)$ be a BFZ seed in $F$ over $\mathbb P$, with cluster $\mathbf x$, coefficient tuple $\mathbf p$, and exchange matrix $B$. Write $I=\{1,\ldots,n\}$.

The seed $\Sigma$ is **totally mutable** if, for every integer $m\ge 0$ and every word $(k_1,\ldots,k_m)\in I^m$, there exist seeds $\Sigma^{(0)},\ldots,\Sigma^{(m)}$ in the same ambient field and over the same coefficient group such that $\Sigma^{(0)}=\Sigma$ and, for each $1\le j\le m$, $\Sigma^{(j)}$ is obtained from $\Sigma^{(j-1)}$ by seed mutation in direction $k_j$. The empty word requires only the initial seed. The definition asks for existence, not uniqueness, of the chain.

## Depends on

- [Mutation of a BFZ seed](mutation-of-a-bfz-seed.md)

## Remarks

By the [matrix prefix criterion for seed mutations](matrix-prefix-criterion-for-seed-mutations.md), total mutability is equivalent to requiring every matrix obtained from $B$ by a finite sequence of matrix mutations to be sign-skew-symmetric: its diagonal vanishes, and each pair of opposite off-diagonal entries is either both zero or of opposite signs. Indeed, every prefix is itself a finite word. Sign-skew-symmetry of $B$ alone checks only the empty word.

The coefficient pairs need not be unique even for a fixed word. Nevertheless, the [ending upper and lower bounds are independent of those choices](seed-bounds-independent-of-coefficient-choices.md).

## Related results

- [Matrix mutation preserves skew-symmetrizability](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable-matrix-mutation.md), so a skew-symmetrizable exchange matrix suffices for total mutability.

## Sources

- A. Berenstein, S. Fomin, and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* 126 (2005), 1–52. In arXiv:math/0305434v3, see §1.2, Definitions 1.2–1.3 and the discussion following Definition 1.3, p. 4, for admissible seed mutation; see §1.5, Problem 1.28, p. 8, for the formulation in terms of total sign-skew-symmetry.
