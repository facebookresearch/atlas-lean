# Feng–Rao majority-voting decoding of algebraic geometry codes

For a one-point dual algebraic geometry code $C_m^\perp = C_{\Omega}(D, m P_\infty)$, the Feng–Rao order bound $d_{\mathrm{FR}}(m)$ lower-bounds the minimum distance, and the Feng–Rao majority-voting algorithm uniquely decodes up to $\lfloor (d_{\mathrm{FR}}(m) - 1)/2 \rfloor$ errors in $O(n^3)$ field operations.

Let $F/\mathbb{F}_q$ be an algebraic function field of genus $g$ with full constant field $\mathbb{F}_q$, let $P_\infty$ be a rational place with Weierstrass semigroup $H = H(P_\infty) = \{\rho_1 < \rho_2 < \dots\} \subseteq \mathbb{N}$, and let $D = P_1 + \dots + P_n$ ($P_i \neq P_\infty$). For each non-gap $\ell \in H$, define

$$
\nu(\ell) = \#\{(a, b) \in H \times H : a + b = \ell\},
$$

and for an integer $m$ defining the dual one-point code $C_m^\perp = C_{\Omega}(D, m P_\infty)$, define the **Feng–Rao (order) bound** by

$$
d_{\mathrm{FR}}(m) = \min\{\nu(\ell) : \ell \in H,\, \ell > m\}.
$$

Then:

1. **Order bound:** $d(C_m^\perp) \ge d_{\mathrm{FR}}(m) \ge m + 1 - 2g$ whenever $C_m^\perp \neq \{0\}$.
2. **Unique decoding up to half the order bound:** Given any received word $y = c + e \in \mathbb{F}_q^n$ with $c \in C_m^\perp$ and Hamming weight $w_H(e) \le \lfloor (d_{\mathrm{FR}}(m) - 1)/2 \rfloor$, the Feng–Rao majority-voting syndrome-extension algorithm iteratively determines all higher-order syndromes $S_{i,j}$ (from the known syndromes $S_{a,b}$ with $\rho_a + \rho_b \le m$) and uniquely recovers the error vector $e$ in $O(n^3)$ operations over $\mathbb{F}_q$.

## Depends on

- [Residue algebraic geometry code and dual code theorem](residue-algebraic-geometry-code-and-duality.md)

## Proof depends on

- [Residue algebraic geometry code and dual code theorem](residue-algebraic-geometry-code-and-duality.md)

## Expansion

Break down into: (1) rank of the two-dimensional syndrome matrix $S = (S_{i,j})$ equals the error weight $t = w_H(e)$; (2) lower bound on the number of candidate pairs $(a, b)$ predicting the next unknown syndrome $S_{i,j}$ via $\nu(\ell)$ and the number of discrepancy pairs; (3) majority-voting correctness whenever $2t < d_{\mathrm{FR}}(m)$ and recovery of error locations/values.

## Sources

- G.-L. Feng and T. R. N. Rao, "Decoding algebraic-geometric codes up to the designed minimum distance", *IEEE Transactions on Information Theory* **39** (1993), 37–45, [doi:10.1109/18.179340](https://doi.org/10.1109/18.179340), Theorems 3.1 and 4.1.
- T. Høholdt, J. H. van Lint, and R. Pellikaan, "Algebraic geometry codes", in *Handbook of Coding Theory*, Vol. 1, Elsevier, 1998, pp. 871–961, Sections 4 and 6.
