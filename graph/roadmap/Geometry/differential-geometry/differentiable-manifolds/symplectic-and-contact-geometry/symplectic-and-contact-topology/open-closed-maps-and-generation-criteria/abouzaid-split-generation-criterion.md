# Abouzaid's split-generation criterion

A full subcategory $\mathcal B$ of the wrapped (or compact exact/monotone) Fukaya category split-generates the entire category whenever the identity element of symplectic (or quantum) cohomology lies in the image of the open–closed map restricted to $HH_{*-n}(\mathcal B)$.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$, and let $\mathcal B \subset \mathcal W(\widehat W)$ be a full $A_\infty$-subcategory over a field $\mathbb K$ (or $\mathbb Z$).

**Theorem (Abouzaid's generation criterion):** If the multiplicative identity $\mathbf 1 \in SH^0(\widehat W)$ lies in the image of the composition

$$
HH_{-n}(\mathcal B, \mathcal B) \longrightarrow HH_{-n}(\mathcal W(\widehat W), \mathcal W(\widehat W)) \xrightarrow{\;[\mathcal{OC}]\;} SH^0(\widehat W),
$$

then the objects of $\mathcal B$ split-generate $\mathcal W(\widehat W)$; equivalently, the inclusion induces a triangulated equivalence $D^\pi(\mathcal B) \xrightarrow{\sim} D^\pi \mathcal W(\widehat W)$.

**Proof reduction:** Pick $\sigma \in HH_{-n}(\mathcal B, \mathcal B)$ with $[\mathcal{OC}](\sigma) = \mathbf 1 \in SH^0(\widehat W)$. For any object $K \in \operatorname{Ob}(\mathcal W(\widehat W))$, unitality of the closed–open map gives $[\mathcal{CO}^0_K](\mathbf 1) = [e_K] \in HW^0(K, K)$. By the Cardy relation,

$$
[e_K] = [\mathcal{CO}^0_K]([\mathcal{OC}](\sigma)) = (-1)^{\frac{n(n+1)}{2}} H^*(\mu)\bigl(HH_*(\Delta)(\sigma)\bigr),
$$

so $[e_K]$ lies in the image of $H^*(\mu) : H^*(\mathcal Y_K^r \otimes_{\mathcal B} \mathcal Y_K^l) \to HW^*(K, K)$. By the universal twisted complex lemma, $\mathcal Y_K^r$ is a direct summand of a twisted complex built from objects of $\mathcal B$, proving split-generation. The same argument holds for compact monotone or Calabi–Yau symplectic manifolds with $SH^*(W)$ replaced by $QH^*(M)$ (or an eigensummand $QH^*(M)_\lambda$ for the monotone Fukaya category $\mathcal F(M)_\lambda$).

## Depends on

- [Algebra and module compatibility of the closed–open and open–closed maps](ring-and-module-compatibility-of-open-closed-maps.md)
- [The Cardy relation for open–closed and closed–open maps](cardy-relation-for-open-closed-maps.md)
- [Universal twisted complex criterion for split-generation](coproduct-bimodule-map-and-universal-twisted-complex.md)

## Proof depends on

- [Algebra and module compatibility of the closed–open and open–closed maps](ring-and-module-compatibility-of-open-closed-maps.md)
- [The Cardy relation for open–closed and closed–open maps](cardy-relation-for-open-closed-maps.md)
- [Universal twisted complex criterion for split-generation](coproduct-bimodule-map-and-universal-twisted-complex.md)

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, Theorem 1.1 (Generation Criterion), [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- N. Sheridan, *On the Fukaya category of a Fano hypersurface in projective space*, Publ. Math. Inst. Hautes Études Sci. 124 (2016), 165–317, Corollary 2.18, [doi:10.1007/s10240-016-0082-8](https://doi.org/10.1007/s10240-016-0082-8).
- A. F. Ritter and I. Smith, *The monotone wrapped Fukaya category and the open-closed string map*, Selecta Math. (N.S.) 23 (2017), 533–642, Theorem 1.4, [doi:10.1007/s00029-016-0255-9](https://doi.org/10.1007/s00029-016-0255-9).
