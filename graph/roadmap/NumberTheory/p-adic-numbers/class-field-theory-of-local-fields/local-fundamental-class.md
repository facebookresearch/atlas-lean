# Local fundamental class and Tate's isomorphism

Let $K$ be a finite extension of $\mathbb{Q}_p$, $L/K$ a finite Galois extension of degree $n$ with group $G$, and
$\mathrm{inv}_{L/K} \colon H^2(G, L^\times) \to \tfrac1n\mathbb{Z}/\mathbb{Z}$ the
[invariant map](invariant-map-of-a-p-adic-field.md). The local fundamental class $u_{L/K}$ is the element of
$H^2(G, L^\times)$ with $\mathrm{inv}_{L/K}(u_{L/K}) = 1/n$. Then:

1. for $L \supseteq E \supseteq K$, $\mathrm{Res}(u_{L/K}) = u_{L/E}$ and $\mathrm{Cor}(u_{L/E}) = [E : K]\, u_{L/K}$,
   and, if $E/K$ is Galois, $\mathrm{Inf}(u_{E/K}) = [L : E]\, u_{L/K}$;
2. for every $r \in \mathbb{Z}$, cup product with $u_{L/K}$ is an isomorphism
   $\hat H^r(G, \mathbb{Z}) \to \hat H^{r+2}(G, L^\times)$; for $r = -2$ it is an isomorphism
   $G^{\mathrm{ab}} \to K^\times / \mathrm{Nm}_{L/K}(L^\times)$.

Milne's proof. Item 1 comes from the kernel–cokernel lemma applied to the restriction maps between
$H^2(K^{\mathrm{al}}/K)$, $H^2(K^{\mathrm{al}}/E)$ and $H^2(K^{\mathrm{al}}/L)$, which the invariant maps identify with
multiplication by $[E : K]$ and $[L : E]$ on $\mathbb{Q}/\mathbb{Z}$, together with $\mathrm{inv}_K \circ \mathrm{Cor} = \mathrm{inv}_E$
(Lemma III.2.7). For item 2, every subgroup $H$ of $G$ fixes an intermediate field $E$, and $H^1(H, L^\times) = 0$
by Hilbert's Theorem 90 while $H^2(H, L^\times)$ is cyclic of order $|H|$ by the invariant map; so
$(G, L^\times)$ satisfies the hypotheses of Tate's theorem, and $u_{L/K}$ generates $H^2(G, L^\times)$
(Theorem III.3.1).

## Depends on

- [Invariant map of a finite extension of the p-adic numbers](invariant-map-of-a-p-adic-field.md), for $\mathrm{inv}_{L/K}$
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for restriction, corestriction, inflation and cup products (its items 1 to 3)

## Proof depends on

- [Invariant map of a finite extension of the p-adic numbers](invariant-map-of-a-p-adic-field.md), for $H^2(H, L^\times)$ cyclic of order $|H|$ (its item 2) and for $\mathrm{inv}_K \circ \mathrm{Cor} = \mathrm{inv}_E$ (its item 3)
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for Tate's theorem (its item 4)
- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md), for $H^1(H, L^\times) = 0$

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: the definition of the fundamental class and Lemma III.2.7
  with its proof (pp. 105–106); Theorem III.3.1 and the sentence before it (p. 107), with footnote 1 on p. 101
  for the hypotheses of Tate's theorem (Theorem II.3.11).
