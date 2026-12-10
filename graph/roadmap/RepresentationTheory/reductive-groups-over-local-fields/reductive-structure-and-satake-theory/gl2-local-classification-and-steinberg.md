# Classification of irreducible smooth representations of GL₂ over a non-archimedean local field

Every irreducible smooth complex representation of $\mathrm{GL}_2(F)$ over a non-archimedean local field $F$ belongs to exactly one of four disjoint classes: one-dimensional characters, irreducible principal series, twisted Steinberg representations, or supercuspidal representations.

Let $F$ be a non-archimedean local field with normalized absolute value $\lvert \cdot \rvert_F$, and let $B = TN$ be the upper-triangular Borel subgroup of $G = \mathrm{GL}_2(F)$. For any two smooth characters $\chi_1, \chi_2 \colon F^\times \to \mathbb{C}^\times$, let $i_{G, B}(\chi_1 \otimes \chi_2)$ denote the normalized parabolically induced representation.

**Theorem (Classification of irreducible smooth representations of $\mathrm{GL}_2(F)$).**

1. **Reducibility of principal series.** The normalized principal series $i_{G,B}(\chi_1 \otimes \chi_2)$ is reducible if and only if $\chi_1 \chi_2^{-1} = \lvert \cdot \rvert_F^{\pm 1}$. When $\chi_1 \chi_2^{-1} = \lvert \cdot \rvert_F$, write $\chi_1 = \chi \lvert \cdot \rvert_F^{1/2}$ and $\chi_2 = \chi \lvert \cdot \rvert_F^{-1/2}$; there is a nonsplit short exact sequence

    $$0 \longrightarrow \mathrm{St}_2 \otimes (\chi \circ \det) \longrightarrow i_{G,B}\bigl(\chi\lvert \cdot \rvert_F^{1/2} \otimes \chi\lvert \cdot \rvert_F^{-1/2}\bigr) \longrightarrow \chi \circ \det \longrightarrow 0,$$

    defining the irreducible **Steinberg representation** $\mathrm{St}_2$ (which is essentially square-integrable and infinite-dimensional). When $\chi_1 \chi_2^{-1} = \lvert \cdot \rvert_F^{-1}$, the same two irreducible constituents appear in the reverse order. When $\chi_1 \chi_2^{-1} \ne \lvert \cdot \rvert_F^{\pm 1}$, $i_{G,B}(\chi_1 \otimes \chi_2)$ is irreducible and isomorphic to $i_{G,B}(\chi_2 \otimes \chi_1)$.

2. **Exhaustive partition.** Every irreducible smooth representation $\pi$ of $\mathrm{GL}_2(F)$ is automatically admissible and belongs to exactly one of four disjoint families:
   - **One-dimensional:** $\chi \circ \det$ for a unique smooth character $\chi \colon F^\times \to \mathbb{C}^\times$;
   - **Irreducible principal series:** $i_{G,B}(\chi_1 \otimes \chi_2)$ with $\chi_1 \chi_2^{-1} \ne \lvert \cdot \rvert_F^{\pm 1}$, uniquely determined by the unordered pair $\{\chi_1, \chi_2\}$;
   - **Special (twisted Steinberg):** $\mathrm{St}_2 \otimes (\chi \circ \det)$ for a unique smooth character $\chi \colon F^\times \to \mathbb{C}^\times$;
   - **Supercuspidal:** irreducible representations with vanishing Jacquet module $r_{T,G}(\pi) = 0$ (equivalently, compactly supported matrix coefficients modulo center).

Boundary check: the non-supercuspidal essentially square-integrable representations are precisely the twisted Steinberg representations, while every supercuspidal representation is essentially square-integrable.

## Depends on

- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for normalized parabolic induction $i_{G,B}(\chi_1 \otimes \chi_2)$ and the Jacquet functor $r_{T,G}$
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for supercuspidal representations and Jacquet's subrepresentation theorem
- [Zelevinsky's classification of the irreducible representations of GLₙ](../representations-of-p-adic-gl-n/zelevinsky-classification.md), for the general Zelevinsky classification specializing to $n = 2$

## Proof depends on

- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for embedding every non-supercuspidal irreducible representation into a principal series
- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for computing $r_{T,G}(i_{G,B}(\chi_1 \otimes \chi_2))$ via the geometric lemma
- [Zelevinsky's classification of the irreducible representations of GLₙ](../representations-of-p-adic-gl-n/zelevinsky-classification.md), for uniqueness up to permutation of $\{\chi_1, \chi_2\}$ and exhaustion of constituents

## Sources

- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter I, §3, Theorem 3.3 ([DOI](https://doi.org/10.1007/BFb0058988)).
- C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, Chapter 3, §9.11, Theorem 9.11 ([DOI](https://doi.org/10.1007/3-540-31511-X)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.5 and §4.8 (Classification of smooth irreducible representations of $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
