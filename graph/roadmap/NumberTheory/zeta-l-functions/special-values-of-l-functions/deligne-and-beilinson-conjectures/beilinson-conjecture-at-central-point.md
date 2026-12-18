# Beilinson–Bloch conjecture at the central point

At the center of symmetry $s = p$ for the odd-weight motive $h^{2p-1}(X)$ of a smooth projective variety $X/\mathbb{Q}$, the Beilinson–Bloch conjecture relates $\operatorname{ord}_{s=p} L(h^{2p-1}(X), s)$ and its leading coefficient to the Chow group of homologically trivial codimension-$p$ cycles and its height pairing.

**Conjecture (Beilinson–Bloch, 1984/1987).** Let $X$ be a smooth projective variety over $\mathbb{Q}$ of dimension $d$, and let $1 \le p \le d$. Denote by $\operatorname{CH}^p(X)^0_{\mathbb{Q}} = \ker\bigl(\operatorname{CH}^p(X)_{\mathbb{Q}} \to H^{2p}_B(X(\mathbb{C}), \mathbb{Q}(p))\bigr)$ the rational Chow group of homologically trivial codimension-$p$ algebraic cycles on $X$. Assume $L(h^{2p-1}(X), s)$ continues analytically to $s = p$. Then:

1. (**Rank equality**) $\operatorname{CH}^p(X)^0_{\mathbb{Q}}$ is finite-dimensional over $\mathbb{Q}$ and

    $$
    \operatorname{ord}_{s = p} L\bigl(h^{2p-1}(X), s\bigr) = \dim_{\mathbb{Q}} \operatorname{CH}^p(X)^0_{\mathbb{Q}}.
    $$

2. (**Height pairing and leading coefficient**) The Beilinson–Bloch height pairing

    $$
    \langle \cdot, \cdot \rangle_{\mathrm{BB}} \colon \operatorname{CH}^p(X)^0_{\mathbb{Q}} \times \operatorname{CH}^{d + 1 - p}(X)^0_{\mathbb{Q}} \longrightarrow \mathbb{R}
    $$

    is nondegenerate, and if $R_{\mathrm{BB}} = \det(\langle z_a, w_b \rangle_{\mathrm{BB}}) \in \mathbb{R}^\times / \mathbb{Q}^\times$ is its regulator with respect to $\mathbb{Q}$-bases of $\operatorname{CH}^p(X)^0_{\mathbb{Q}}$ and $\operatorname{CH}^{d+1-p}(X)^0_{\mathbb{Q}}$, then

    $$
    \frac{L^*\bigl(h^{2p-1}(X), p\bigr)}{c^+\bigl(h^{2p-1}(X)(p)\bigr)\,R_{\mathrm{BB}}} \in \mathbb{Q}^\times.
    $$

## Expansion

This conjecture generalizes BSD to higher-dimensional algebraic cycles. Key sub-nodes needed for partial expansions include:

- construction of the unconditional Beilinson–Bloch local and global height pairings for homologically trivial cycles with disjoint supports (Beilinson 1987, Bloch 1984);
- Gross–Zagier and Yuan–Zhang–Zhang formulas for $d = 1$ and Shimura curves;
- arithmetic Gan–Gross–Prasad conjectures for higher-dimensional cycles on unitary and orthogonal Shimura varieties.

## Depends on

- [Beilinson's conjectures for non-critical L-values](beilinson-conjectures-for-non-critical-values.md)
- [Deligne periods of a pure motive](deligne-periods-of-a-motive.md)
- [Strong Birch and Swinnerton-Dyer conjecture](../../../arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/strong-bsd-conjecture.md)

## Proof depends on

- [Beilinson's conjectures for non-critical L-values](beilinson-conjectures-for-non-critical-values.md)
- [Strong Birch and Swinnerton-Dyer conjecture](../../../arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/strong-bsd-conjecture.md)

## Sources

- Alexander A. Beilinson, *Height pairing between algebraic cycles*, in *K-Theory, Arithmetic and Geometry*, Lecture Notes in Mathematics 1289, Springer, 1987, 1–26, <https://doi.org/10.1007/BFb0078364>.
- Spencer Bloch, *Height pairings for algebraic cycles*, Journal of Pure and Applied Algebra 34 (1984), no. 2–3, 119–145, <https://doi.org/10.1016/0022-4049(84)90032-X>.
