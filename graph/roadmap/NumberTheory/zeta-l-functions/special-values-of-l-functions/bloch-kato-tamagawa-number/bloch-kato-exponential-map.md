# Bloch–Kato exponential map

For a finite extension $K/\mathbb{Q}_p$ and a de Rham $p$-adic Galois representation $V$ of $G_K$, the Bloch–Kato exponential map $\exp_V$ is the canonical connecting homomorphism from the tangent space $D_{\mathrm{dR}}(V)/\operatorname{Fil}^0 D_{\mathrm{dR}}(V)$ onto $H^1_e(G_K, V) \subseteq H^1_f(G_K, V)$.

**Definition (Bloch–Kato exponential map).** Let $p$ be a prime, $K/\mathbb{Q}_p$ a finite extension, and $V$ a finite-dimensional de Rham $\mathbb{Q}_p$-representation of $G_K = \operatorname{Gal}(\overline{K}/K)$. Tensoring the fundamental exact sequence of $p$-adic Hodge theory

$$
0 \longrightarrow \mathbb{Q}_p \longrightarrow B_{\mathrm{cris}}^{\varphi = 1} \longrightarrow B_{\mathrm{dR}} / B_{\mathrm{dR}}^+ \longrightarrow 0
$$

with $V$ over $\mathbb{Q}_p$ and taking continuous $G_K$-cohomology yields an exact sequence

$$
0 \longrightarrow H^0(G_K, V) \longrightarrow D_{\mathrm{cris}}(V)^{\varphi = 1} \longrightarrow D_{\mathrm{dR}}(V) / \operatorname{Fil}^0 D_{\mathrm{dR}}(V) \xrightarrow{\;\exp_V\;} H^1(G_K, V) \longrightarrow H^1\bigl(G_K, B_{\mathrm{cris}}^{\varphi = 1} \otimes_{\mathbb{Q}_p} V\bigr).
$$

The connecting homomorphism

$$
\exp_V \colon D_{\mathrm{dR}}(V) / \operatorname{Fil}^0 D_{\mathrm{dR}}(V) \longrightarrow H^1(G_K, V)
$$

is the **Bloch–Kato exponential map**. Its image is precisely the exponential subgroup $H^1_e(G_K, V) \subseteq H^1_f(G_K, V)$, and its kernel is $D_{\mathrm{cris}}(V)^{\varphi = 1} / H^0(G_K, V)$.

## Remarks

The source's claims beyond the statement above. For $V = \mathbb{Q}_p(1)$, on a sufficiently small open neighbourhood of $0$ in $K$ where the classical $p$-adic exponential converges (e.g. $\{x \in K : v_p(x) > \frac{1}{p-1}\}$), the map $\exp_{\mathbb{Q}_p(1)}$ coincides with the classical $p$-adic exponential followed by the Kummer map, and extends by $\mathbb{Q}_p$-linearity to an isomorphism $K \cong D_{\mathrm{dR}}(\mathbb{Q}_p(1))/\operatorname{Fil}^0 \xrightarrow{\sim} H^1_e(G_K, \mathbb{Q}_p(1)) = H^1_f(G_K, \mathbb{Q}_p(1)) \cong \widehat{\mathcal{O}_K^\times} \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$ (Bloch–Kato 1990, Examples 3.9 and 3.10.1, pp. 359–360).

## Depends on

- [Fundamental exact sequence of p-adic Hodge theory](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/fundamental-exact-sequence.md)
- [Bloch–Kato subgroups of local Galois cohomology](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-subgroups.md)
- [de Rham representations](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/de-rham-representations.md)
- [Crystalline representations](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/crystalline-representations.md)
- [The p-adic exponential on a neighbourhood of zero](../../../p-adic-numbers/p-adic-exponential.md)

## Proof depends on

- [Fundamental exact sequence of p-adic Hodge theory](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/fundamental-exact-sequence.md)
- [Bloch–Kato subgroups of local Galois cohomology](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-subgroups.md)
- [Bloch–Kato dimension formula](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/bloch-kato-dimension-formula.md)
- [The p-adic exponential on a neighbourhood of zero](../../../p-adic-numbers/p-adic-exponential.md)

## Sources

- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, §3.9–§3.10, Examples 3.9 and 3.10.1, pp. 355–361, <https://doi.org/10.1007/978-0-8176-4574-8_9>.
- Kazuya Kato, *Lectures on the approach to Iwasawa theory for Hasse–Weil $L$-functions via $B_{\mathrm{dR}}$, Part I*, in *Arithmetic Algebraic Geometry*, Lecture Notes in Mathematics 1553, Springer, 1993, Chapter II, §1.2, <https://doi.org/10.1007/BFb0084729>.
