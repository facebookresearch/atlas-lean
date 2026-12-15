# Kernel of the global Artin map of a number field

Let $K$ be a number field with idèle class group $C_K = \mathbb{I}_K / K^\times$, and let
$\phi_K \colon \mathbb{I}_K \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ be its [global Artin map](../global-artin-map.md).
For an infinite place $v$ of $K$ let $K_v^{\times,0}$ be the connected component of $K_v^\times$
containing $1$ ($\mathbb{C}^\times$ if $v$ is complex, $\mathbb{R}_{>0}$ if $v$ is real), viewed in
$\mathbb{I}_K$ as the idèles with component in $K_v^{\times,0}$ at $v$ and $1$ elsewhere. Then the kernel
of $\phi_K$ is the closure in $\mathbb{I}_K$ of $K^\times \prod_{v \mid \infty} K_v^{\times,0}$, and the
image of this closure in $C_K$ is the connected component of $C_K$ containing $1$.

## Depends on

- [Global Artin map](../global-artin-map.md)
- [Topological idele class group](../../adeles-and-ideles/topological-idele-class-group.md)

## Proof depends on

- [Global reciprocity law](../global-reciprocity-law.md), for the triviality on $K^\times$
- [Existence theorem of global class field theory](../../existence-theorem/existence-of-class-fields.md), for the kernel as the intersection of the open subgroups of finite index that contain $K^\times$

## Expansion

Milne (Remark V.5.7(a)) proves that the kernel contains the closure: $\prod_{v \mid \infty} K_v^{\times,0}$
and $K^\times$ lie in the kernel, and the kernel is closed because $\phi_K$ is continuous and
$\mathrm{Gal}(K^{\mathrm{ab}}/K)$ is Hausdorff. He states without proof that the closure is the whole
kernel ("It is a theorem that this is precisely the kernel") and that its image in $C_K$ is the connected
component of $1$; Sutherland (Remark 28.5) states the same without proof. The missing input is a page for
the identity component of $C_K$ as the intersection of its open subgroups of finite index.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Remark V.5.7(a) (the kernel contains the closure,
  with proof; it is the closure, and its image in $C_K$ is the connected component of $1$, stated
  without proof); Remark V.4.11 (the same inclusion for the inverse limit of the ray class groups, and
  "In fact, it equals it", without proof).
- A. V. Sutherland, *Number Theory I* (MIT 18.785, Fall 2021), Lecture 28, "Global class field theory,
  the Chebotarev density theorem", <https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf>:
  Remark 28.5, p. 5 (for a number field the kernel of the global Artin map on $C_K$ is the connected
  component of the identity).
