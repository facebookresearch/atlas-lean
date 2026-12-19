# The Cassels–Tate pairing does not depend on the choices

Let $K$, $A$, $A^\vee$, $m$, $a \in \text{Ш}(K, A)$ and $a' \in \text{Ш}(K, A^\vee)$ be as in
[The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), and for
Cassels–Tate data for $(a, a', m)$ let $\bar c_v \in \mathrm{Br}(K_v)$ be the class of the cocycle $\bar\gamma_v$.

1. For fixed global choices $\tau$, $\tau'$, $\sigma$ and $\bar\varepsilon$, the class $\bar c_v$ does not depend on the local
   choices of $\beta_v$ and $Q_v$. Hence $\bar c_v = 0$ for all but finitely many $v$, whatever the local choices.
2. The sum $\sum_v \mathrm{inv}_v(\bar c_v) \in \mathbb{Q}/\mathbb{Z}$ does not depend on the choices of $\tau$, $\tau'$, $\sigma$ and
   $\bar\varepsilon$.

So, for fixed $m$, the value $\sum_v \mathrm{inv}_v(\bar c_v)$ of the construction of
[the Cassels–Tate pairing](cassels-tate-pairing-of-an-abelian-variety.md) depends only on $a$ and $a'$.

## Depends on

- [The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), for the Cassels–Tate data and the classes $\bar c_v$
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)

## Proof depends on

- [Local Kummer lifts in the Cassels–Tate construction](local-kummer-lifts-in-the-cassels-tate-construction.md), for the local lifts in the Kummer image at level $m^2$
- [The unramified Kummer image at good reduction](../selmer-and-shafarevich-tate-groups/unramified-kummer-image-at-good-reduction.md), for the unramified local condition at level $m^2$ away from bad reduction and $m$
- [The Weil pairing and the Cartier duality of A[m] and its dual](weil-pairing-and-cartier-duality.md), item 2 at $m$ for a change of $\beta_v$ and at $m^2$ for a change of the global representative $\tau^{\prime}$ of the dual class
- [The Weil pairing is biadditive, Galois-equivariant and compatible in m](bilinearity-of-the-weil-pairing.md), for the coboundary formula of $\vee$
- [The reduction lemma for isogenies over the ring of S-integers](../selmer-and-shafarevich-tate-groups/reduction-lemma-for-isogenies.md), for the Kummer sequences
- [Places of good reduction](../selmer-and-shafarevich-tate-groups/places-of-good-reduction.md), for $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$ at the places outside $T$
- [Néron–Ogg–Shafarevich criterion for abelian varieties, easy direction: ℓ-power torsion](../../../../AlgebraicGeometry/abelian-varieties/good-reduction-l-power-torsion-unramified.md), for trivial inertia action on the prime-power parts of $A[m^2]$ at the good places away from $m$
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md), for the coboundary rule
- Item 1 of the local class field theory page above: $H^2(\operatorname{Gal}(L/K_v),\mathcal O_L^\times)=0$ for a finite unramified extension $L/K_v$. This is the finite-support input, distinct from the invariant map in item 2.
- [The local invariants of a global class in H² sum to zero](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/sum-of-local-invariants.md), for the sum, not termwise invariance, when a global $2$-cocycle is added to $\bar\varepsilon$

## Expansion

- Compare two choices of $Q_v$ over the same $\beta_v$ by a coboundary. For a change of $\beta_v$ by a local point, express the difference using the two local Kummer images and prove its vanishing, using local triviality of $a'$.
- Outside the archimedean places, bad reduction, the primes over $m$ and the finite exceptional set for the global cochains, show that $\rho_v$ represents an unramified Kummer class at level $m^2$. Pass to an unramified unit-valued cocycle and apply the vanishing of the second cohomology of units for finite unramified extensions.
- Account for adding a global cocycle to $\bar\varepsilon$ by reciprocity. For a change of $\sigma$ by an $A[m]$-valued cochain, adjust $\bar\varepsilon$ by its cup product with $\tau'$.
- For changes of $\tau$ by coboundaries and global Kummer representatives, vary $\sigma$, $\beta_v$ and $Q_v$ compatibly. For $\tau'$ separate the coboundary calculation from the comparison of the pairings at levels $m$ and $m^2$ for a global Kummer representative, using local orthogonality at the higher level.

## Sources

- B. Poonen and M. Stoll, [*The Cassels-Tate pairing on polarized abelian varieties*](https://arxiv.org/pdf/math/9911267#page=35), Annals of Mathematics (2) 150 (1999), §12.2, pp. 1143–1144, for the cochains, sign convention and independence of the value. The remark on local triviality in §3.2, p. 1117, concerns the analogous Albanese–Picard construction.
- J. S. Milne, [*Arithmetic Duality Theorems*](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87), 2nd ed. (2006), Chapter I, proof of Proposition 6.9, p. 79, for the local lifts and independence of the pairing value. For the order of subtraction use Poonen and Stoll, as suggested in Milne's footnote 14.
