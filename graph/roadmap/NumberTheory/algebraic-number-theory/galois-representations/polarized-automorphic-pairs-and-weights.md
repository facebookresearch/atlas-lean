# Polarized automorphic pairs and their weights

Let $n \geq 1$ be an integer. Let $F$ be a totally real number field or a totally imaginary
quadratic extension of a totally real number field. Write $F^+$ for its maximal totally real
subfield and $c$ for complex conjugation on $F$ (the identity if $F$ is totally real).
Write $\mathbb{A}_K$ for the adeles of a number field $K$.

A **polarized automorphic pair** for $\mathrm{GL}_n$ over $F$ consists of an automorphic
representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ and a continuous character
$\chi \colon \mathbb{A}_{F^+}^{\times}/(F^+)^{\times} \to \mathbb{C}^{\times}$ satisfying both conditions:

- The value $\chi_u(-1)$ of the local character is independent of the infinite place $u$ of
  $F^+$. If $F$ is totally imaginary, this common value must be $(-1)^n$.
- With $\pi^c$ obtained by applying $c$ to the matrix entries before acting, $\pi^\vee$ the
  contragredient and $N_{F/F^+}$ the idele norm, one has

    $$\pi^c \cong \pi^\vee \otimes (\chi \circ N_{F/F^+} \circ \det).$$

The pair is **cuspidal** if $\pi$ is cuspidal. It is **regular algebraic** if its archimedean
part $\pi_\infty$ has the infinitesimal character of an irreducible algebraic representation
of $\operatorname{Res}_{F/\mathbb{Q}}\mathrm{GL}_n$, the restriction of scalars to $\mathbb{Q}$.

For each embedding $s \colon F \hookrightarrow \mathbb{C}$ take integers
$a_{s,1} \geq \cdots \geq a_{s,n}$. Let $\Xi_a$ be the external tensor product, over these
embeddings, of the irreducible algebraic representations of $\mathrm{GL}_n(\mathbb{C})$ of
highest weights $(a_{s,1},\ldots,a_{s,n})$. The pair has **weight** $a$ if $\pi_\infty$ has
the infinitesimal character of the **dual** $\Xi_a^\vee$.

## Depends on

- [A quadratic extension of the maximal real subfield](../number-fields-embeddings/cm-fields/a-quadratic-extension-of-the-maximal-real-subfie.md), for the totally imaginary case
- [Idele class characters](../adeles-class-field-theory/hecke-characters/is-idele-class-char.md)
- [Norm compatibility of the global Artin map](../adeles-class-field-theory/reciprocity-law/norm-compatibility.md), for the definition of the relative idele norm
- [Automorphic forms, cusp forms and automorphic representations](../../../RepresentationTheory/automorphic-representations/automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Tensor product theorem for automorphic representations](../../../RepresentationTheory/automorphic-representations/automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the archimedean part
- [Harish-Chandra modules](../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-real-reductive-groups/harish-chandra-modules.md), for the action of the centre of the enveloping algebra defining the infinitesimal character
- [Classification of algebraic representations of the general linear group](../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/classification-of-algebraic-representations.md), for the factors of $\Xi_a$

## Proof depends on

None: this is a definition.

## Sources

- T. Barnet-Lamb, T. Gee, D. Geraghty and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. 179 (2014), 501–609, [arXiv:1010.2561v2](https://arxiv.org/abs/1010.2561v2),
  Notation, p. 9 (fields), and §2.1, p. 31 (pairs, regular algebraicity and weight). Here $\chi$
  denotes the character throughout, including in the sign condition where the source writes $\mu$.
