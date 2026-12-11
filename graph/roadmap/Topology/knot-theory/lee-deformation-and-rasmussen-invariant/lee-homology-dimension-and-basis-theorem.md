# Lee's theorem on the dimension and canonical basis of Lee homology

For every oriented link $L$ with $|L|$ components, the rational Lee homology $H_{\mathrm{Lee}}(L)$ has dimension $2^{|L|}$ with canonical basis $\{[\mathfrak{s}_o]\}$ indexed by the $2^{|L|}$ orientations of $L$; in particular, for every knot $K$, $H_{\mathrm{Lee}}(K) \cong \mathbb{Q}^2$ is concentrated in homological degree $0$.

**Theorem (Lee 2005, Theorem 4.2 and Proposition 4.3; Rasmussen 2010, Section 2.4).** Let $D$ be a diagram of an oriented link $L$ with $|L| \ge 1$ components. For each orientation $o$ of $L$, partition $L = L_o^+ \sqcup L_o^-$ into the components where $o$ agrees with or opposes the fixed orientation of $L$. Then:

1. The homology classes $\{[\mathfrak{s}_o]\}$, as $o$ ranges over the $2^{|L|}$ orientations of $L$, form a $\mathbb{Q}$-vector-space basis of $H_{\mathrm{Lee}}(L)$; hence

$$
\dim_{\mathbb{Q}} H_{\mathrm{Lee}}(L) = 2^{|L|}.
$$

2. The class $[\mathfrak{s}_o]$ lies in homological degree

$$
i(\mathfrak{s}_o) = 2 \operatorname{lk}(L_o^+, L_o^-),
$$

where $\operatorname{lk}(L_o^+, L_o^-)$ is the linking number between $L_o^+$ and $L_o^-$ computed with respect to the fixed orientation of $L$.
3. When $L = K$ is a knot ($|L| = 1$), $H_{\mathrm{Lee}}^i(K) = 0$ for all $i \ne 0$, and $H_{\mathrm{Lee}}^0(K) = \mathbb{Q}[\mathfrak{s}_o] \oplus \mathbb{Q}[\mathfrak{s}_{\bar{o}}] \cong \mathbb{Q}^2$, where $o$ and $\bar{o}$ are the two opposite orientations of $K$.

## Depends on

- [Lee spectral sequence from Khovanov homology to Lee homology](lee-spectral-sequence.md)
- [Lee canonical orientation generators](lee-canonical-orientation-generators.md)

## Proof depends on

- [Lee canonical orientation generators](lee-canonical-orientation-generators.md)
- [Lee's filtered Frobenius algebra deformation](lee-filtered-frobenius-algebra.md)
- [Skein long exact sequence in Khovanov homology](../khovanov-homology/khovanov-skein-long-exact-sequence.md)

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Theorem 4.2 and Proposition 4.3, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.4, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
