# Non-commutative calculus on Hochschild cohomology and homology

For a cohomologically unital $A_\infty$-category, Hochschild cohomology acts on Hochschild homology by contraction (cap product) and Lie derivative, interlocking with the Gerstenhaber algebra and Connes' differential $B$ through the non-commutative Cartan homotopy formulas.

Let $\mathcal A$ be a small strictly (or cohomologically) unital $A_\infty$-category over a field $\mathbb K$. On cohomology $(HH^*(\mathcal A), HH_*(\mathcal A))$ (using cohomological grading on $CC_*(\mathcal A)$ so $|B| = -1$):

1. **Cap product (contraction):** For every homogeneous $d_{CC}$-cocycle $\phi \in CC^r(\mathcal A)$, inserting $\phi$ into a consecutive block of inputs of a cyclic chain and multiplying into the leading slot via $\mu$ defines a cochain map $\iota_\phi : CC_*(\mathcal A) \to CC_{*+r}(\mathcal A)$ descending to a left graded module action of $(HH^*(\mathcal A), \cup)$ on $HH_*(\mathcal A)$:

$$
\iota_{\phi \cup \psi}(\alpha) = \iota_\phi(\iota_\psi(\alpha)), \qquad \iota_{1}(\alpha) = \alpha.
$$

2. **Lie derivative:** For such $\phi$, applying it to each position of a cyclic chain (including the leading slot) defines a degree-$(r-1)$ cochain map $L_\phi : CC_*(\mathcal A) \to CC_{*+r-1}(\mathcal A)$ descending to a graded Lie algebra action of $(HH^*(\mathcal A)[1], [\cdot, \cdot])$ on $HH_*(\mathcal A)$:

$$
[L_\phi, L_\psi] = L_{[\phi, \psi]}.
$$

3. **Non-commutative Cartan identities (Tamarkin–Tsygan calculus):** On $(HH^*(\mathcal A), HH_*(\mathcal A))$, the operators $\iota_\phi$, $L_\phi$, and Connes' operator $B$ satisfy the graded commutator relations

$$
[L_\phi, \iota_\psi] = \iota_{[\phi, \psi]}, \qquad [B, \iota_\phi] = L_\phi, \qquad [B, L_\phi] = 0,
$$

where $[P, Q] = P \circ Q - (-1)^{|P||Q|} Q \circ P$. Thus $(HH^*(\mathcal A), HH_*(\mathcal A), \cup, [\cdot, \cdot], \iota, L, B)$ forms a **calculus** (non-commutative Cartan calculus) analogous to polyvector fields acting on differential forms.

## Depends on

- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](hochschild-chain-complex-of-an-a-infinity-category.md)
- [Gerstenhaber algebra structure on Hochschild cohomology](gerstenhaber-algebra-on-hochschild-cohomology.md)

## Proof depends on

- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](hochschild-chain-complex-of-an-a-infinity-category.md)
- [Gerstenhaber algebra structure on Hochschild cohomology](gerstenhaber-algebra-on-hochschild-cohomology.md)

## Sources

- D. Tamarkin and B. Tsygan, *The ring of differential operators on forms in noncommutative calculus*, Proc. Sympos. Pure Math. 73 (2005), 105–131, §2–3, [doi:10.1090/pspum/073/2131013](https://doi.org/10.1090/pspum/073/2131013).
- M. Khalkhali, *On Cartan homotopy formulas in cyclic homology*, Manuscripta Math. 94 (1997), 111–132, §2–3, [doi:10.1007/bf02677842](https://doi.org/10.1007/bf02677842).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, Theorem 11.2.1 (Calculus structure on Hochschild complexes), [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
