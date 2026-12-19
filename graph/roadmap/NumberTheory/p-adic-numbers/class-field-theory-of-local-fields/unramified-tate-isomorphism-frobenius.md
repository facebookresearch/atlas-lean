# Tate's isomorphism for an unramified extension sends Frobenius to a uniformizer

Let $K$ be a finite extension of $\mathbb{Q}_p$, $L/K$ a finite unramified extension of degree $n$ with group $G$
and Frobenius element $\sigma$, and $\pi$ a uniformizer of $K$. Under the isomorphism
$G = \hat H^{-2}(G, \mathbb{Z}) \to \hat H^0(G, L^\times) = K^\times / \mathrm{Nm}_{L/K}(L^\times)$ given by the
[local fundamental class](local-fundamental-class.md) $u_{L/K}$, the Frobenius element $\sigma$ maps to the class of
$\pi$. The class of $\pi$ does not depend on the uniformizer chosen, since every unit of $K$ is a norm from $L$.

Milne's proof computes the isomorphism through the construction in the proof of Tate's theorem, not through
cup products. With $L^\times = U_L \cdot \pi^{\mathbb{Z}}$ and the generator $f(\sigma^i) = i/n$ of
$\mathrm{Hom}(G, \mathbb{Q}/\mathbb{Z})$, the fundamental class is represented by the cocycle $\varphi$ with
$\varphi(\sigma^i, \sigma^j) = 1$ for $i + j \le n - 1$ and $\pi$ for $i + j > n - 1$. The isomorphism is the
composite of the connecting maps $\hat H^{-2}(G, \mathbb{Z}) \to \hat H^{-1}(G, I_G)$ and
$\hat H^{-1}(G, I_G) \to \hat H^0(G, L^\times)$ of the sequences $0 \to I_G \to \mathbb{Z}[G] \to \mathbb{Z} \to 0$
and $0 \to L^\times \to L^\times(\varphi) \to I_G \to 0$, where $L^\times(\varphi)$ is the splitting module of
$\varphi$; $\sigma$ maps first to the class of $\sigma - 1$, and the norm of the basis element $x_\sigma$ of the
splitting module is $\prod_{i=1}^{n-1} \varphi(\sigma, \sigma^i) = \pi$ (Proposition III.1.9).

## Depends on

- [Local fundamental class and Tate's isomorphism](local-fundamental-class.md), for the isomorphism $G \to K^\times / \mathrm{Nm}_{L/K}(L^\times)$
- [Existence and uniqueness of the Frobenius element under trivial inertia](../../../RingTheory/ramification/frobenius-elements/frobenius-elements-under-trivial-inertia/exists-unique-of-inertia-eq-bot.md), for the Frobenius element $\sigma$

## Proof depends on

- [Cohomology of the units of an unramified extension of local fields](units-of-an-unramified-extension.md), for the units of $K$ being norms (its item 2)
- [Invariant map of a finite extension of the p-adic numbers](invariant-map-of-a-p-adic-field.md), for the unramified invariant map, which gives the cocycle $\varphi$
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for the construction of the isomorphism in Tate's theorem (its item 4)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: "The local Artin map" in Section III.1, Proposition III.1.9
  with its proof and Remark III.1.10 (pp. 101–103), which uses Tate's own definition of the isomorphism in
  Theorem II.3.11.
