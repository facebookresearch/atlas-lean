# Bloch–Kato dual exponential map

For a finite extension $K/\mathbb{Q}_p$ and a de Rham representation $V$ of $G_K$, Kato's dual exponential map $\exp^*_{V^*(1)}$ is the local Tate dual of $\exp_V$, landing in $\operatorname{Fil}^0 D_{\mathrm{dR}}(V^*(1))$ with kernel equal to $H^1_g(G_K, V^*(1))$.

**Definition (Bloch–Kato dual exponential map).** Let $K/\mathbb{Q}_p$ be a finite extension and $V$ a de Rham $\mathbb{Q}_p$-representation of $G_K$, with Tate dual $V^*(1) = \operatorname{Hom}_{\mathbb{Q}_p}(V, \mathbb{Q}_p(1))$. Consider the two nondegenerate $\mathbb{Q}_p$-bilinear pairings:

1. local Tate duality

    $$
    \langle \cdot, \cdot \rangle_{\mathrm{Tate}} \colon H^1(G_K, V) \times H^1\bigl(G_K, V^*(1)\bigr) \xrightarrow{\;\cup\;} H^2\bigl(G_K, \mathbb{Q}_p(1)\bigr) \cong \mathbb{Q}_p;
    $$

2. the de Rham trace pairing

    $$
    \langle \cdot, \cdot \rangle_{\mathrm{dR}} \colon \bigl(D_{\mathrm{dR}}(V)/\operatorname{Fil}^0 D_{\mathrm{dR}}(V)\bigr) \times \operatorname{Fil}^0 D_{\mathrm{dR}}\bigl(V^*(1)\bigr) \longrightarrow K \xrightarrow{\;\operatorname{Tr}_{K/\mathbb{Q}_p}\;} \mathbb{Q}_p.
    $$

The **Bloch–Kato dual exponential map**

$$
\exp^*_{V^*(1)} \colon H^1\bigl(G_K, V^*(1)\bigr) \longrightarrow \operatorname{Fil}^0 D_{\mathrm{dR}}\bigl(V^*(1)\bigr)
$$

is the unique $\mathbb{Q}_p$-linear map adjoint to $\exp_V$ under these pairings: for every $x \in D_{\mathrm{dR}}(V)/\operatorname{Fil}^0 D_{\mathrm{dR}}(V)$ and every $y \in H^1(G_K, V^*(1))$,

$$
\bigl\langle \exp_V(x),\, y \bigr\rangle_{\mathrm{Tate}} = \bigl\langle x,\, \exp^*_{V^*(1)}(y) \bigr\rangle_{\mathrm{dR}}.
$$

By Bloch–Kato orthogonality ($H^1_e(G_K, V)^\perp = H^1_g(G_K, V^*(1))$), the kernel of $\exp^*_{V^*(1)}$ is precisely $H^1_g(G_K, V^*(1))$, and $\exp^*_{V^*(1)}$ factors as an injection $H^1(G_K, V^*(1)) / H^1_g(G_K, V^*(1)) \hookrightarrow \operatorname{Fil}^0 D_{\mathrm{dR}}(V^*(1))$ whose cokernel is dual to $\ker(\exp_V) = D_{\mathrm{cris}}(V)^{\varphi = 1} / H^0(G_K, V)$.

## Depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato orthogonality](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-orthogonality.md)
- [Bloch–Kato dimension formula](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-dimension-formula.md)

## Proof depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato orthogonality](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-orthogonality.md)
- [Bloch–Kato dimension formula](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-dimension-formula.md)

## Sources

- Kazuya Kato, *Lectures on the approach to Iwasawa theory for Hasse–Weil $L$-functions via $B_{\mathrm{dR}}$, Part I*, in *Arithmetic Algebraic Geometry*, Lecture Notes in Mathematics 1553, Springer, 1993, Chapter II, §1.2, Theorem 1.2.1, <https://doi.org/10.1007/BFb0084729>.
- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, §3.8–§3.11, <https://doi.org/10.1007/978-0-8176-4574-8_9>.
