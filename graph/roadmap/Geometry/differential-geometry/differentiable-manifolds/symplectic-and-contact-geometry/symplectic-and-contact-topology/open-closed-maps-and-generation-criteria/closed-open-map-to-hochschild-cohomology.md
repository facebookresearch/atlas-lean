# The closed–open string map $\mathcal{CO} : QH^*(M)$ / $SH^*(W) \to HH^*(\mathcal F)$

The closed–open string map sends Hamiltonian Floer cochains to Hochschild cochains of a Fukaya category by counting rigid perturbed pseudoholomorphic disks with one incoming interior puncture, $k \ge 0$ incoming boundary punctures, and one outgoing boundary puncture.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$ (or a closed symplectic manifold $(M, \omega)$ with quantum cohomology $QH^*(M)$ over $\Lambda$), and let $\mathcal F$ denote $\mathcal W(\widehat W)$ (resp. $\mathcal F(M)$).

1. **Moduli space of closed–open disks:** For every integer $k \ge 0$, let $\mathcal R_{k, 1}^1$ be the smooth $k$-dimensional moduli space of disks $S = D^2 \setminus \{z_{\mathrm{in}}, \zeta_0, \zeta_1, \dots, \zeta_k\}$ equipped with one incoming interior puncture $z_{\mathrm{in}} \in \operatorname{int}(D^2)$ (carrying an asymptotic marker pointing toward $\zeta_0$), one outgoing boundary puncture $\zeta_0 \in \partial D^2$, and $k$ cyclically ordered incoming boundary punctures $\zeta_1, \dots, \zeta_k \in \partial D^2$, modulo $\operatorname{PSL}(2, \mathbb R)$. Its compactification $\overline{\mathcal R}_{k, 1}^1$ has boundary strata matching the Hochschild cochain differential $d_{CC}$ on $CC^*(\mathcal F)$ and the Hamiltonian Floer differential on $SC^*(W)$.

2. **Chain-level closed–open map $\mathcal{CO}$:** Using consistent regular perturbation data with a positive cylindrical end at $z_{\mathrm{in}}$ and strip-like ends at $\zeta_0, \dots, \zeta_k$, counting rigid index-$0$ perturbed pseudoholomorphic maps $u : S \to \widehat W$ defines a degree-$0$ cochain map $\mathcal{CO} : SC^*(\widehat W) \to CC^*(\mathcal W(\widehat W))$ whose length-$k$ component takes an orbit $\gamma \in SC^*(\widehat W)$ and chords $x_j \in CW^*(L_{j-1}, L_j)$ to $\mathcal{CO}^k(\gamma)(x_k, \dots, x_1) \in CW^*(L_0, L_k)$.

3. **Induced map on cohomology and length-$0$ projection:** Passing to cohomology yields the **closed–open string map**

$$
[\mathcal{CO}] : SH^*(\widehat W) \longrightarrow HH^*(\mathcal W(\widehat W)) \qquad \bigl(\text{resp. } [\mathcal{CO}] : QH^*(M) \longrightarrow HH^*(\mathcal F(M))\bigr).
$$

Projecting to length $k = 0$ at a single object $K$ gives the map $[\mathcal{CO}^0_K] : SH^*(\widehat W) \to HW^*(K, K)$ (resp. $QH^*(M) \to HF^*(K, K)$) counting disks with one interior input and one boundary output on $K$.

## Depends on

- [Hochschild cochain complex of an $A_\infty$-category](../hochschild-calculus-and-calabi-yau-structures/hochschild-cochain-complex-of-an-a-infinity-category.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Proof depends on

- [Hochschild cochain complex of an $A_\infty$-category](../hochschild-calculus-and-calabi-yau-structures/hochschild-cochain-complex-of-an-a-infinity-category.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §5.4, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, §5.4, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- N. Sheridan, *On the Fukaya category of a Fano hypersurface in projective space*, Publ. Math. Inst. Hautes Études Sci. 124 (2016), 165–317, §2.5, [doi:10.1007/s10240-016-0082-8](https://doi.org/10.1007/s10240-016-0082-8).
