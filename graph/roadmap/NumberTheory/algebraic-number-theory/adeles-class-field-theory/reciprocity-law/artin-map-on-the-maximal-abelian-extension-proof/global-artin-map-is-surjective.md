# The global Artin map of a number field is surjective

Let $K$ be a number field, fix an algebraic closure $\overline{K}$, let $K^{\mathrm{ab}} \subseteq \overline{K}$
be the maximal abelian extension of $K$, and let
$\phi_K \colon \mathbb{I}_K \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ be the [global Artin map](../global-artin-map.md)
of $K$. Then $\phi_K$ is surjective.

## Depends on

- [Global Artin map](../global-artin-map.md)

## Proof depends on

- [Global reciprocity law](../global-reciprocity-law.md), for the triviality on $K^\times$ and the surjectivity of each $\phi_{L/K}$
- [Compactness of the norm-one idèle class group](../../adeles-and-ideles/compactness-of-the-norm-one-idele-class-group.md), for the compact group through which the restriction of $\phi_K$ to the norm-one idèles factors

## Expansion

Milne (Remark V.5.7(a) and Summary V.5.10) and Sutherland (Remark 28.5) state the surjectivity of
$\phi_K$ without printing a proof for $\phi_K$ itself. Milne's Remark V.4.11 proves the analogous
statement for the map from $\mathbb{I}_K$ to the inverse limit of the ray class groups $C_{\mathfrak{m}}$:
its image is dense because each map $\mathbb{I}_K \to C_{\mathfrak{m}}$ is onto; already the restriction
to $\mathbb{I}^1$ maps onto each $C_{\mathfrak{m}}$, so the image of $\mathbb{I}^1$ is dense; that image is
compact, because the map factors through the compact group $\mathbb{I}^1/K^\times$, and therefore
complete; so the map is onto. A proof for $\phi_K$ adapts this argument from the ray class groups to the
groups $\mathrm{Gal}(L/K)$, for $L$ running through the finite abelian extensions of $K$ in
$K^{\mathrm{ab}}$.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Remark V.5.7(a) (in the number field case the map
  $\phi_K$ is surjective); Summary V.5.10 (a continuous surjective homomorphism); Remark V.4.11 (the
  density-and-compactness argument, for the inverse limit of the ray class groups).
- A. V. Sutherland, *Number Theory I* (MIT 18.785, Fall 2021), Lecture 28, "Global class field theory,
  the Chebotarev density theorem", <https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf>:
  Remark 28.5, p. 5 (for a number field the global Artin map is surjective).
