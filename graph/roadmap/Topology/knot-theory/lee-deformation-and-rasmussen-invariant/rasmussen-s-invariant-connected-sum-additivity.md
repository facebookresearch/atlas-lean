# Additivity of Rasmussen's s-invariant under connected sum

Rasmussen's invariant is additive under connected sum of smooth oriented knots: $s(K_1 \# K_2) = s(K_1) + s(K_2)$.

**Theorem (Rasmussen 2010, Section 3.2).** For any two smooth oriented knots $K_1, K_2$ in $\mathbb{R}^3$ and their oriented connected sum $K_1 \# K_2$,

$$
s(K_1 \# K_2) = s(K_1) + s(K_2).
$$

The proof uses the single-saddle cobordism $S : K_1 \sqcup K_2 \to K_1 \# K_2$ of Euler characteristic $\chi(S) = -1$ together with the filtered Künneth isomorphism $H_{\mathrm{Lee}}^0(K_1 \sqcup K_2) \cong H_{\mathrm{Lee}}^0(K_1) \otimes_{\mathbb{Q}} H_{\mathrm{Lee}}^0(K_2)$. Since $\Phi_S$ has filtered degree $\ge -1$ and acts non-trivially on canonical generators, evaluating on $\alpha_1 \otimes \alpha_2$ with $s(\alpha_i) = s_{\max}(K_i)$ yields $s_{\max}(K_1 \# K_2) \ge s_{\max}(K_1) + s_{\max}(K_2) - 1$, hence $s(K_1 \# K_2) \ge s(K_1) + s(K_2)$ (using $s_{\max} = s + 1$). Applying the same inequality to the mirror images $\overline{K_1}$ and $\overline{K_2}$ and using mirror symmetry $s(\overline{K}) = -s(K)$ yields the reverse inequality $s(K_1 \# K_2) \le s(K_1) + s(K_2)$.

## Depends on

- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)

## Proof depends on

- [Cobordism-induced maps on Lee homology and canonical generators](lee-homology-cobordism-map-on-canonical-generators.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)
- [Mirror symmetry of Rasmussen's s-invariant](rasmussen-s-invariant-mirror-symmetry.md)
- [Mirror duality and disjoint-union Künneth formula for Khovanov homology](../khovanov-homology/khovanov-mirror-duality-and-disjoint-union.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 3.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
