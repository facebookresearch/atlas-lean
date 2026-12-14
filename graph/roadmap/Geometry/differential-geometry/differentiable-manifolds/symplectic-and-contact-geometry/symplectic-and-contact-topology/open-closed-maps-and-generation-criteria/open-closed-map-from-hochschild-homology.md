# The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$

The open–closed string map sends Hochschild chains of a Fukaya category to Hamiltonian Floer cochains by counting rigid perturbed pseudoholomorphic disks with incoming boundary punctures and one outgoing interior puncture, inducing a canonical map from Hochschild homology to quantum or symplectic cohomology.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$ (or, in the compact monotone/Calabi–Yau setting, a closed symplectic manifold $(M, \omega)$ with quantum cohomology $QH^*(M)$ over the Novikov field $\Lambda$), and let $\mathcal F$ denote $\mathcal W(\widehat W)$ (resp. $\mathcal F(M)$).

1. **Moduli space of open–closed disks:** For every integer $k \ge 1$, let $\mathcal R_k^1$ be the smooth $(k - 1)$-dimensional moduli space of disks $S = D^2 \setminus \{\zeta_1, \dots, \zeta_k, z_{\mathrm{out}}\}$ carrying $k$ cyclically ordered incoming boundary punctures $\zeta_1, \dots, \zeta_k \in \partial D^2$ and one outgoing interior puncture $z_{\mathrm{out}} \in \operatorname{int}(D^2)$ equipped with an asymptotic marker pointing toward $\zeta_1$, modulo $\operatorname{PSL}(2, \mathbb R)$. Its compactification $\overline{\mathcal R}_k^1$ has codimension-$1$ boundary strata corresponding to boundary disk bubbling (reproducing the cyclic bar differential $b$ on $CC_*(\mathcal F)$) and interior cylinder breaking (reproducing the Hamiltonian Floer differential on $SC^*(W)$).

2. **Chain-level open–closed map $\mathcal{OC}$:** For a consistent regular choice of perturbation data with strip-like ends at $\zeta_1, \dots, \zeta_k$ and a negative cylindrical end at $z_{\mathrm{out}}$, counting rigid index-$0$ perturbed pseudoholomorphic maps $u : S \to \widehat W$ with boundary arcs mapped to Lagrangians $(L_0, \dots, L_{k-1})$ and asymptotic inputs $x_j \in CW^*(L_{j-1}, L_j)$ (cyclically with $L_k = L_0$) and output orbit $\gamma \in SC^*(W)$ defines a cochain map of degree $n$:

$$
\mathcal{OC} : CC_*(\mathcal W(\widehat W)) \longrightarrow SC^{*+n}(\widehat W).
$$

3. **Induced map on Hochschild homology:** Passing to cohomology yields the **open–closed string map**

$$
[\mathcal{OC}] : HH_{*-n}(\mathcal W(\widehat W)) \longrightarrow SH^*(\widehat W) \qquad \bigl(\text{resp. } [\mathcal{OC}] : HH_{*-n}(\mathcal F(M)) \longrightarrow QH^*(M)\bigr),
$$

which restricts on any full $A_\infty$-subcategory $\mathcal B \subset \mathcal W(\widehat W)$ to $[\mathcal{OC}] : HH_{*-n}(\mathcal B) \to SH^*(\widehat W)$.

## Depends on

- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](../hochschild-calculus-and-calabi-yau-structures/hochschild-chain-complex-of-an-a-infinity-category.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Proof depends on

- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](../hochschild-calculus-and-calabi-yau-structures/hochschild-chain-complex-of-an-a-infinity-category.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §5.1–5.3, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, §5.3, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- N. Sheridan, *On the Fukaya category of a Fano hypersurface in projective space*, Publ. Math. Inst. Hautes Études Sci. 124 (2016), 165–317, §2.6, [doi:10.1007/s10240-016-0082-8](https://doi.org/10.1007/s10240-016-0082-8).
