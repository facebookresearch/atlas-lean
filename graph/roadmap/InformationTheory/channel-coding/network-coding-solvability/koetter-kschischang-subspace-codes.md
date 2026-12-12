# Koetter–Kschischang subspace codes for random network coding

Random linear network coding turns transmission into an operator channel on subspaces, and codes of subspaces with large subspace distance, including efficiently decodable Reed–Solomon-like constructions, correct errors and erasures in this channel.

**Theorem (Koetter–Kschischang, 2008).** Let $W = \mathbb{F}_q^N$ and let $\mathcal{P}(W)$ be its set of subspaces with the subspace distance $d_S(U, V) = \dim(U + V) - \dim(U \cap V)$. The operator channel takes a transmitted subspace $V$ to $U = \mathcal{H}_k(V) \oplus E$, where $\mathcal{H}_k(V)$ is a $k$-dimensional subspace of $V$ (with $\rho = \dim V - k$ erasures) and $E$ is a subspace with $\dim E = t$ errors. A code $\mathcal{C} \subseteq \mathcal{P}(W)$ with minimum subspace distance $D$ uniquely determines $V$ from $U$ by minimum-distance decoding whenever $2(t + \rho) < D$. Moreover, for $\ell \le m$ and $1 \le k \le \ell$, there is a code of $q^{mk}$ subspaces of dimension $\ell$ in $\mathbb{F}_q^{\ell + m}$ (lifted evaluations of linearized polynomials) with minimum subspace distance $2(\ell - k + 1)$ and a polynomial-time decoder correcting $\rho$ erasures and $t$ errors whenever $\rho + t < \ell - k + 1$.

## Expansion

Correctability follows because $d_S$ is a metric and $d_S(V, U) \le t + \rho$. The construction lifts a Gabidulin-type code: the subspace spanned by the rows of $[\,I_\ell \mid f(\alpha_1), \ldots\,]$, i.e. pairs $(\alpha_i, f(\alpha_i))$ for a linearized polynomial $f$ of $q$-degree below $k$; intersections of two such subspaces are controlled by the root spaces of differences of linearized polynomials. Decoding interpolates a bivariate linearized polynomial vanishing on the received subspace, in analogy with Sudan-style decoding of Reed–Solomon codes.

Key unstated prerequisites needed before this node is ready for formalization:

- Subspace distance and the Grassmannian over a finite field.
- Linearized polynomials and Gabidulin codes.
- Random linear network coding as an operator channel.

## Depends on

- [Ho et al. random linear network coding](ho-random-linear-network-coding.md)

## Proof depends on

- [Ho et al. random linear network coding](ho-random-linear-network-coding.md)
- [Gabidulin maximum rank distance codes](../../error-correcting-codes/reed-solomon-codes/gabidulin-mrd-codes.md)
- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Sources

- R. Koetter and F. R. Kschischang, "Coding for errors and erasures in random network coding", *IEEE Transactions on Information Theory* 54(8) (2008), 3579–3591, [doi:10.1109/TIT.2008.926449](https://doi.org/10.1109/TIT.2008.926449) (main theorems).
