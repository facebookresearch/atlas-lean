# The category of equational theories

The *category of equational theories* $\mathbf{ET}$ has [equational theories](../linear-regular-equational-theories.md) $T = (L, A)$ as its objects. A morphism from $T = (L, A)$ to $T' = (L', A')$ in $\mathbf{ET}$ is an equivalence class $[I]$ of [interpretations](../interpretations-of-equational-theories.md) $I : T \to T'$ under the equivalence relation $I \sim I'$ that holds when

$$
A' \vdash I(f) = I'(f) : \vec x_n
$$

for every $n \in \omega$ and every $f \in L_n$. With interpretations identified in this way, equational theories and their interpretations form a [category](../../../../../CategoryTheory/categories-and-functors/category.md) $\mathbf{ET}$.

Two equational theories $T$ and $T'$ are *isomorphic* in $\mathbf{ET}$ when there exist morphisms $[I] : T \to T'$ and $[J] : T' \to T$ in $\mathbf{ET}$ that are mutually inverse, meaning $[J] \circ [I] = \mathrm{id}_T$ and $[I] \circ [J] = \mathrm{id}_{T'}$.

## Remarks

The source's claims beyond the statement above. Szawiel and Zawadowski state that equational theories and interpretations identified modulo provable equality form the category $\mathbf{ET}$ without printing formulas for composition or identities (Section 2, pp. 4–5), and use mutually inverse interpretations to show isomorphism in $\mathbf{ET}$ (Section 6, p. 26). For $\mathbb{S}$-relative $\lambda$-ary algebraic theories, Kawase defines a category $\mathbf{Th}_\lambda^{\mathbb{S}}$ whose morphisms are equivalence classes modulo provable equality, with composition $(\sigma \circ \rho)(\omega) = (\omega^\rho)^\sigma$ and identity $\omega^{\mathrm{id}} = \omega$ (Section 2, Definitions 2.13 and 2.16(i), pp. 669–670).

## Depends on

- [Linear-regular equational theories](../linear-regular-equational-theories.md)
- [Interpretations of equational theories](../interpretations-of-equational-theories.md)
- [Category](../../../../../CategoryTheory/categories-and-functors/category.md)

## Proof depends on

None.

## Sources

- S. Szawiel and M. Zawadowski, "Theories of analytic monads", [arXiv:1204.2703v2](https://arxiv.org/abs/1204.2703v2) (28 April 2012): Section 2, pp. 4–5 (the category $\mathbf{ET}$ of equational theories and identification of interpretations modulo provable equality), and Section 6, p. 26 (isomorphism in $\mathbf{ET}$ via mutually inverse interpretations). Published in *Mathematical Structures in Computer Science* 24(6), 2014, article e240604, doi:10.1017/S0960129513000868 (not read; unverified).
- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1) (22 April 2012): Section 2, p. 2 (interpretations and their identification modulo provable equality). Published in *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X (not read; unverified).
- Y. Kawase, "Relativized universal algebra via partial Horn logic", *Theory and Applications of Categories* 45(18), 2026, pp. 660–716, [published PDF](http://www.tac.mta.ca/tac/volumes/45/18/45-18.pdf): Section 2, Definitions 2.13 and 2.16(i), pp. 669–670 (the category $\mathbf{Th}_\lambda^{\mathbb{S}}$ of $\mathbb{S}$-relative $\lambda$-ary algebraic theories, its composition and its identity morphisms).
