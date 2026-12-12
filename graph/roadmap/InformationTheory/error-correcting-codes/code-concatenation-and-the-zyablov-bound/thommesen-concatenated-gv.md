# Thommesen concatenated codes meeting the Gilbert–Varshamov bound

Binary linear concatenated codes with a Reed-Solomon outer code and independent uniformly random inner linear maps, one per outer coordinate, meet the Gilbert-Varshamov bound with probability tending to one; the rate-one inner case is stated here.

**Theorem (Thommesen, 1983).** Fix $0 < R < 1$ and $\epsilon > 0$. For $k \ge 1$ let $q = 2^k$, identify $\mathbb{F}_{q}$ with $\mathbb{F}_2^k$ by a fixed basis, let $N_k = q - 1$ and $K_k = \lceil R N_k \rceil$, and let $\mathcal{C}_{\mathrm{out}}$ be a Reed–Solomon code over $\mathbb{F}_q$ of length $N_k$ and dimension $K_k$. Let $\phi_1, \ldots, \phi_{N_k} : \mathbb{F}_2^k \to \mathbb{F}_2^k$ be independent uniformly random $\mathbb{F}_2$-linear maps (uniform $k \times k$ binary matrices), and let $\mathcal{C}$ be the binary code of length $k N_k$ obtained by replacing each symbol $c_i$ of each outer codeword by $\phi_i(c_i)$. Then, with probability tending to $1$ as $k \to \infty$, the map from $\mathcal{C}_{\mathrm{out}}$ to $\mathcal{C}$ is injective (so $\mathcal{C}$ has rate $K_k/N_k \to R$) and $\mathcal{C}$ has relative minimum distance at least

$$
H_2^{-1}(1 - R) - \epsilon,
$$

where $H_2^{-1}$ is the inverse of the binary entropy function on $[0, \tfrac12]$. This is the case of inner codes of rate one in Thommesen's theorem, which also allows random inner codes of smaller rate for suitable pairs of inner and outer rates.

## Expansion

For a fixed nonzero outer codeword with $w$ nonzero symbols, the images $\phi_i(c_i)$ of the nonzero symbols are independent and uniformly distributed on $\mathbb{F}_2^k$, so its binary image is uniform on a set of $2^{kw}$ words supported on $kw$ coordinates, and the probability that its weight is at most $\delta k N_k$ is at most $2^{kw(H_2(\delta N_k/w) - 1)}$ for $\delta N_k \le w/2$. The number of outer codewords of weight $w$ is at most $\binom{N_k}{w} q^{w - (N_k - K_k)}$ by the MDS weight distribution, and $w \ge N_k - K_k + 1$. A union bound over $w$ with these estimates shows that the total probability of a nonzero codeword of relative weight below $H_2^{-1}(1 - R) - \epsilon$ (including weight zero, which would violate injectivity) tends to $0$, because $\binom{N_k}{w} \le 2^{N_k}$ is negligible against $2^{\Theta(k N_k)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Concatenated codes and Reed–Solomon codes as maximum distance separable codes, with their weight distribution bound.
- Images of nonzero vectors under uniformly random linear maps are uniform.
- Binomial tail bounds through the binary entropy function and the union bound over outer weights.

## Depends on

- [Product distance of concatenated linear codes](concatenation-distance-product.md)
- [Reed-Solomon codes meet the Singleton bound](../reed-solomon-codes/min-dist-code-eq-singleton.md)
- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)

## Proof depends on

- [Product distance of concatenated linear codes](concatenation-distance-product.md)
- [Reed-Solomon codes meet the Singleton bound](../reed-solomon-codes/min-dist-code-eq-singleton.md)
- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)
- [Zyablov bound for explicit linear codes](zyablov-bound.md)
- [Random linear codes have distance near the Gilbert-Varshamov bound with high probability](../asymptotic-bounds-and-linear-code-existence/distance-of-random-linear-codes.md)

## Sources

- C. Thommesen, "The existence of binary linear concatenated codes with Reed–Solomon outer codes which asymptotically meet the Gilbert–Varshamov bound", *IEEE Transactions on Information Theory* 29(6) (1983), 850–853, [doi:10.1109/TIT.1983.1056765](https://doi.org/10.1109/TIT.1983.1056765) (main theorem on Reed–Solomon outer codes with varying random nonsystematic inner codes; the rate-one inner case is the special case stated above).
