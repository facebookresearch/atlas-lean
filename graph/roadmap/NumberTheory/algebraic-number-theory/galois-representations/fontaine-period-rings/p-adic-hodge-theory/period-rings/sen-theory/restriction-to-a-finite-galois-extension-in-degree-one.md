# Restriction to a finite Galois extension in degree-one cohomology of C-representations

Let $K$ be a $p$-adic field, $C$ the completion of $\bar K$, $\eta \colon G_K \to \mathcal{O}_K^\times$ a continuous character, $C(\eta)$ the space $C$ with the twisted action $g.c = \eta(g)g(c)$, and $K' \subset \bar K$ a finite Galois extension of $K$ inside the splitting field of $\eta$. Then restriction $H^1_{\mathrm{cont}}(G_K, C(\eta)) \to H^1_{\mathrm{cont}}(G_{K'}, C(\eta))$ is injective. Its image is the subgroup of invariants under the natural action of $\operatorname{Gal}(K'/K) = G_K/G_{K'}$, giving an isomorphism

$$H^1_{\mathrm{cont}}(G_K, C(\eta)) \xrightarrow{\ \sim\ } H^1_{\mathrm{cont}}(G_{K'}, C(\eta))^{\operatorname{Gal}(K'/K)}.$$

## Depends on

- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- [The Hochschild–Serre spectral sequence](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/hochschild-serre-spectral-sequence.md), or [the five term exact sequence](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/five-term-exact-sequence.md), applied to abstract cochains ("If we ignore continuity conditions on cocycles"). With the vanishing of the cohomology of the finite group $\operatorname{Gal}(K'/K)$ in positive degrees on $\mathbb{Q}$-vector spaces ([Vanishing of cohomology on modules uniquely divisible by the primes dividing the order](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/vanishing-on-modules-uniquely-divisible-by-the-order.md)), this gives restriction isomorphisms $H^n_{\mathrm{alg}}(G_K, C(\eta)) \cong H^n_{\mathrm{alg}}(G_{K'}, C(\eta))^{\operatorname{Gal}(K'/K)}$ for $n \ge 1$.
- the passage from abstract to continuous $1$-cocycles because $G_{K'}$ is open in $G_K$: a $1$-cocycle on $G_K$ satisfies $c(gh) = c(g) + g\,c(h)$, so it is continuous when its restriction to the open subgroup $G_{K'}$ is.

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Theorem 14.3.4, pp. 254–255 ("Since $G_{K'}$ is open in $G_K$, it follows that for $n = 1$ this restriction isomorphism induces an isomorphism" in continuous cohomology). The earlier degree-1 step for $\eta = 1$, p. 254, uses the left exact sequence $0 \to H^1(\operatorname{Gal}(K'/K), K') \to H^1(G_K, C_K) \to H^1(G_{K'}, C_K)$.
