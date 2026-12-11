# Modular function as a ratio of Willis scales

For every topological group automorphism $\alpha$ of a tdlc group $G$, the Haar module satisfies $\Delta(\alpha) = s(\alpha) / s(\alpha^{-1})$; in particular, $G$ is unimodular if and only if $s(g) = s(g^{-1})$ for all $g \in G$.

**Theorem (Willis, 1994, 2001).** Let $G$ be a totally disconnected locally compact Hausdorff group with a left Haar measure $\mu$, and let $\alpha \in \mathrm{Aut}(G)$ be a topological group automorphism with Haar module $\Delta(\alpha) \in \mathbb{R}_{>0}$ defined by $\mu(\alpha(E)) = \Delta(\alpha)\,\mu(E)$ for measurable $E \subseteq G$. Then

$$
\Delta(\alpha) = \frac{s(\alpha)}{s(\alpha^{-1})}.
$$

In particular, for inner automorphisms $\alpha_g(x) = g x g^{-1}$, the modular character defined by $\mu(E g^{-1}) = \Delta(g)\,\mu(E)$ satisfies $\Delta(g) = s(g) / s(g^{-1})$ (under the opposite convention $\mu(E g) = \Delta_{\mathrm{R}}(g)\,\mu(E)$, one has $\Delta_{\mathrm{R}}(g) = s(g^{-1}) / s(g)$), so $G$ is unimodular if and only if $s(g) = s(g^{-1})$ for all $g \in G$.

**Proof (following Willis, 1994, Corollary 1).** Let $U \le G$ be a compact open subgroup tidy for $\alpha$ (which is also tidy for $\alpha^{-1}$). Because $U$ is compact and open, $0 < \mu(U) < \infty$ and $0 < \mu(U \cap \alpha(U)) < \infty$. Left-invariance of $\mu$ gives $\mu(\alpha(U)) = [\alpha(U) : A]\,\mu(A)$ and $\mu(U) = [U : A]\,\mu(A)$, where $A = \alpha(U) \cap U$. Since $\alpha$ is an automorphism, $[U : A] = [\alpha^{-1}(U) : U \cap \alpha^{-1}(U)] = s(\alpha^{-1})$. Dividing the two equations yields

$$
\Delta(\alpha) = \frac{\mu(\alpha(U))}{\mu(U)} = \frac{[\alpha(U) : \alpha(U) \cap U]}{[\alpha^{-1}(U) : U \cap \alpha^{-1}(U)]} = \frac{s(\alpha)}{s(\alpha^{-1})}.
$$

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Modular function of a locally compact group](../../../../MeasureTheory/haar-measure/modular-character.md)

## Proof depends on

- [Structure theorem for minimizing subgroups (minimizing iff tidy)](minimizing-subgroups-are-exactly-tidy-subgroups.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Modular function of a locally compact group](../../../../MeasureTheory/haar-measure/modular-character.md)

## Sources

- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.2(iii).
- George A. Willis, *The structure of totally disconnected, locally compact groups*, Math. Ann. 300 (1994), no. 2, 341–363, [DOI 10.1007/BF01450491](https://doi.org/10.1007/BF01450491), Corollary 1.
- George A. Willis, *Further properties of the scale function on a totally disconnected group*, J. Algebra 237 (2001), no. 1, 142–164, [DOI 10.1006/jabr.2000.8584](https://doi.org/10.1006/jabr.2000.8584), Section 3.
