# Mayer–Vietoris sequences for de Rham cohomology

For an open cover $M = U \cup V$ of a smooth manifold, restriction and partition-of-unity splitting yield exact Mayer–Vietoris sequences in both ordinary de Rham cohomology (contravariant) and compactly supported de Rham cohomology (covariant under extension by zero).

Let $M$ be a Hausdorff, second-countable smooth manifold without boundary, and let $U, V \subseteq M$ be open subsets with $M = U \cup V$.

**Ordinary Mayer–Vietoris sequence.** The short exact restriction sequence on $\Omega^*(M)$, $\Omega^*(U) \oplus \Omega^*(V)$, and $\Omega^*(U \cap V)$ (sending $\omega \mapsto (\omega|_U, \omega|_V)$ and $(\alpha, \beta) \mapsto \beta|_{U \cap V} - \alpha|_{U \cap V}$) induces the long exact sequence

$$\cdots \to H^k_{\mathrm{dR}}(M) \to H^k_{\mathrm{dR}}(U) \oplus H^k_{\mathrm{dR}}(V) \to H^k_{\mathrm{dR}}(U \cap V) \xrightarrow{\delta} H^{k+1}_{\mathrm{dR}}(M) \to \cdots$$

**Compactly supported Mayer–Vietoris sequence.** Letting $j_U, j_V$ denote extension by zero from $U \cap V$ into $U$ and $V$ (and $i_U, i_V$ extension into $M$), the short exact sequence $\omega \mapsto (-j_{U*}\omega, j_{V*}\omega)$ and $(\alpha, \beta) \mapsto i_{U*}\alpha + i_{V*}\beta$ induces the long exact sequence

$$\cdots \to H^k_{c,\mathrm{dR}}(U \cap V) \to H^k_{c,\mathrm{dR}}(U) \oplus H^k_{c,\mathrm{dR}}(V) \to H^k_{c,\mathrm{dR}}(M) \xrightarrow{\delta_c} H^{k+1}_{c,\mathrm{dR}}(U \cap V) \to \cdots$$

Exactness uses a smooth partition of unity subordinate to $\{U, V\}$.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Proper pullback and gluing by zero](../proper-pullback-and-gluing-by-zero.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Proper pullback and gluing by zero](../proper-pullback-and-gluing-by-zero.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §2, pp. 22–26.
- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 17, Theorem 17.20, pp. 453–455.
