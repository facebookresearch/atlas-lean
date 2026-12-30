# The global Artin map is surjective and open

Let $K$ be a number field and $\phi_K \colon \mathbb{I}_K \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ its [global Artin map](global-artin-map.md). Let $\mathbb{I}_K^1$ be the subgroup of norm-one
idèles, and for an infinite place $v$ let $K_v^{\times,0}$ be the identity component of $K_v^\times$, viewed in $\mathbb{I}_K$. Then:

1. the kernel of $\phi_K$ is closed and contains $K^\times$ and $K_v^{\times,0}$ for every infinite place $v$;
2. $\phi_K$ is surjective, and already its restriction to $\mathbb{I}_K^1$ is;
3. $\phi_K$ is open, and so is the surjective homomorphism $\mathbb{I}_K^1 / K^\times \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ that it induces.

## Depends on

- [Global Artin map](global-artin-map.md)
- [Norm-one idele class group](../adeles-and-ideles/norm-one-idele-class-group.md)

## Proof depends on

- [Global reciprocity law](global-reciprocity-law.md), for the triviality on $K^\times$ and the surjectivity on finite extensions
- [Compactness of the norm-one idele class group](../adeles-and-ideles/compactness-of-the-norm-one-idele-class-group.md)
- [Adelic norm](../adeles-and-ideles/adelic-norm.md)
- [A continuous map from a compact space to a Hausdorff space is closed](../../../../Topology/compactness/maps-from-compact-to-hausdorff/closed-map.md), for the closed image and for the openness

## Expansion

A good expansion states separately that a continuous surjective homomorphism from a compact group onto a Hausdorff group is open.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, Remark V.5.7(a) and Summary V.5.10, for the surjectivity, and
  Remark V.4.11, for the argument through a dense and compact image, given there for the ray class groups (not read; unverified).
- A. V. Sutherland, *Number Theory I* (MIT 18.785, Fall 2021), Lecture 28, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf>, Remark 28.5, for the surjectivity (not read; unverified).
  The form given here and its proof are derived here.
