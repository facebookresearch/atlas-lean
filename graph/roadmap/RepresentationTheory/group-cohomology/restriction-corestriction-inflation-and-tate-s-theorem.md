# Restriction, corestriction, inflation and Tate's theorem in group cohomology

This node is still to be broken down. It covers the functorial maps of the cohomology of a finite group
that the cohomological proofs of class field theory use, Tate's theorem and the elementary computations
these proofs rely on, following Milne's Chapter II. Let $G$ be a finite group, $H$ a subgroup and $M$ a
$G$-module; $\hat H^r$ denotes Tate cohomology, which agrees with ordinary cohomology for $r \ge 1$. It
contains the following statements; the clauses it contained that other pages now state are listed, unchanged, under
Remarks.

1. **Corestriction.** Restriction to a Sylow $p$-subgroup is injective on the $p$-primary component of
   $H^r(G, M)$ (Milne, Corollary II.1.33). On $\hat H^{-2}(\cdot, \mathbb{Z}) = (\cdot)^{\mathrm{ab}}$,
   corestriction from $H$ to $G$ is the map $H^{\mathrm{ab}} \to G^{\mathrm{ab}}$ induced by the inclusion
   (Milne, Proposition II.3.2(a)).
2. **Cup products.** For $G$ cyclic, cup product with the class $\delta\chi$ of an injective character
   $\chi \colon G \to \mathbb{Q}/\mathbb{Z}$ is an isomorphism $\hat H^r(G, M) \to \hat H^{r+2}(G, M)$, a periodicity
   isomorphism (Milne, Remark II.3.5, which refers to Serre's *Local Fields*, VIII §4, for the proof).
3. **Tate's theorem.** If $C$ is a $G$-module such that, for every subgroup $H$ of $G$, $H^1(H, C) = 0$ and
   $H^2(H, C)$ is cyclic of order $|H|$, then for every generator $\gamma$ of $H^2(G, C)$ cup product with $\gamma$
   is an isomorphism $\hat H^r(G, \mathbb{Z}) \to \hat H^{r+2}(G, C)$ for all $r$; for $r = -2$ it is an isomorphism
   $G^{\mathrm{ab}} \to \hat H^0(G, C)$ (Milne, Theorem II.3.11 and Remark II.3.13). These isomorphisms commute with
   restriction and corestriction when the generators are compatible (Milne, the discussion after Theorem III.3.1).
4. **Products, unions and the trivial module.** Cohomology and Tate cohomology commute with products of
   $G$-modules (Milne, Proposition II.1.25) and with directed unions, or direct limits, of $G$-modules
   (Milne, Section II.4); for the trivial module, $\hat H^{-1}(G, \mathbb{Z}) = 0$ (the norm is multiplication by
   $|G|$).

## Expansion

This node is still to be broken down. A good expansion states and links: the injectivity of restriction to a Sylow
subgroup on $p$-primary components; corestriction on $\hat H^{-2}(\cdot, \mathbb{Z})$ as the map of abelianizations;
the periodicity isomorphisms of a cyclic group as cup product with $\delta\chi$; the cup-product form of
[Tate's theorem](tate-cohomology-and-the-herbrand-quotient/tate-s-theorem.md), its case $r = -2$ and its compatibility
with restriction and corestriction; products of modules and direct limits for Tate cohomology; and
$\hat H^{-1}(G, \mathbb{Z}) = 0$.

## Depends on

- [Abelianization of a group](../../GroupTheory/commutators-and-engel-conditions/abelianization.md), for $G^{\mathrm{ab}}$ and $H^{\mathrm{ab}}$ and the map $H^{\mathrm{ab}} \to G^{\mathrm{ab}}$ in items 1 and 3
- [Tate cohomology groups of a finite group](tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), for the Tate cohomology groups of a finite group, for all the items
- [Cup products in Tate cohomology](cup-products/cup-products-in-tate-cohomology.md), for cup products, in items 2 and 3
- [Tate's theorem](tate-cohomology-and-the-herbrand-quotient/tate-s-theorem.md), for the hypotheses and the
  isomorphisms of item 3

## Proof depends on

- [Periodicity of Tate cohomology for finite cyclic groups](tate-cohomology-and-the-herbrand-quotient/nonempty-periodicity-iso.md), for the cyclic case of Tate's theorem

## Remarks

The node's statement also contained the following clauses, kept here unchanged, each followed by the page that states
it:

- "There are corestriction maps $\mathrm{Cor} \colon H^r(H, M) \to H^r(G, M)$, given on $H^0$ by
  $m \mapsto \sum_{s \in G/H} s m$, such that $\mathrm{Cor} \circ \mathrm{Res}$ is multiplication by the index
  $(G : H)$ (Milne, Proposition II.1.30)": [Corestriction for subgroups of finite index](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction-for-subgroups-of-finite-index.md)
  and [Corestriction after restriction for subgroups of finite index](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction-after-restriction-for-subgroups-of-finite-index.md).
- "Consequently $|G|$ kills $H^r(G, M)$ for $r > 0$, these groups are finite when $M$ is finitely generated":
  [Corestriction after restriction for subgroups of finite index](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction-after-restriction-for-subgroups-of-finite-index.md)
  and [Cohomology in positive degrees is torsion](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-in-positive-degrees-is-torsion.md).
- "Restriction and corestriction extend to Tate cohomology with the same properties, and Shapiro's lemma holds for it
  (Milne, Section II.3, before Proposition 3.2)": [Res](tate-cohomology-and-the-herbrand-quotient/res.md),
  [Cor](tate-cohomology-and-the-herbrand-quotient/cor.md),
  [Res comp cor](tate-cohomology-and-the-herbrand-quotient/res-comp-cor.md),
  [Restriction and corestriction on Tate cohomology](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/restriction-and-corestriction-on-tate-cohomology.md)
  and [Shapiro's lemma for Tate cohomology](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/shapiro-s-lemma-for-tate-cohomology.md).
- "**Inflation–restriction.** If $H$ is normal, $r > 0$ and $H^j(H, M) = 0$ for $0 < j < r$, then
  $0 \to H^r(G/H, M^H) \to H^r(G, M) \to H^r(H, M)$, by inflation and restriction, is exact (Milne,
  Proposition II.1.34)": [The five term exact sequence](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/five-term-exact-sequence.md).
- "The cup products $H^r(G, M) \times H^s(G, N) \to H^{r+s}(G, M \otimes N)$, with their compatibility with the
  connecting maps of exact sequences that stay exact after tensoring, and with restriction, corestriction and
  inflation (Milne, Propositions II.1.38 and II.1.39), and their extension to Tate cohomology":
  [Cup products in Tate cohomology](cup-products/cup-products-in-tate-cohomology.md).
- "the identification $H^2(G, \mathbb{Z}) \cong \mathrm{Hom}(G, \mathbb{Q}/\mathbb{Z})$ by the connecting map of
  $0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$ (Milne, Lemma II.3.3(c))":
  [H² of the integers and the characters of a finite group](tate-cohomology-and-the-herbrand-quotient/h2-of-z-and-characters.md).
- "If $H^1(H, M) = 0 = H^2(H, M)$ for every subgroup $H$ of $G$, then $\hat H^r(G, M) = 0$ for all $r$ (Milne,
  Theorem II.3.10)": [Vanishing of Tate cohomology from degrees one and two](tate-cohomology-and-the-herbrand-quotient/vanishing-from-the-first-two-degrees.md).
- Milne's Theorem II.3.11 itself, the isomorphism $\hat H^r(G, \mathbb{Z}) \to \hat H^{r+2}(G, C)$ depending only on
  the generator: [Tate's theorem](tate-cohomology-and-the-herbrand-quotient/tate-s-theorem.md); item 3 keeps its
  cup-product form.
- For ordinary cohomology, "with directed unions, or direct limits, of $G$-modules (Milne, Section II.4)":
  [Cohomology commutes with direct limits](continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-commutes-with-direct-limits.md).
- "for the trivial module, $\hat H^0(G, \mathbb{Z}) = \mathbb{Z}/|G|\mathbb{Z}$, … and $H^1(G, \mathbb{Z}) = 0$
  (Milne, Lemma II.3.3(b))": [Tate cohomology of ℤ in degrees zero and one](tate-cohomology-and-the-herbrand-quotient/tate-cohomology-of-z-in-degrees-zero-and-one.md).

The node's earlier Expansion read: "A good expansion has a page for each numbered item, splitting the first into the
formula $\mathrm{Cor} \circ \mathrm{Res} = (G : H)$ and its consequences."

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, Chapter II: Proposition 1.25, Example 1.29,
  Proposition 1.30, Corollaries 1.31–1.33, Proposition 1.34, Propositions 1.38 and 1.39; in Section 3,
  the extension of restriction, corestriction and Shapiro's lemma to Tate cohomology, Proposition 3.2,
  Lemma 3.3, Remark 3.5, Theorems 3.10 and 3.11 and Remark 3.13; Section 4 (direct limits); Section III.3,
  the discussion after Theorem 3.1.
