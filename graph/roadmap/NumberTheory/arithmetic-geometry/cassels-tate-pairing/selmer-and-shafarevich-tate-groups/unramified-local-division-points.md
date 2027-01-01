# Unramified division fields of local Kummer classes

Let $A$ be an abelian variety over a number field $K$. Let $S$ be a set of places of $K$ containing all archimedean
places and all places of bad reduction of $A$. Let $m \ge 1$ be an integer invertible in the ring of $S$-integers. Suppose all
points of $A_m = A[m](\bar K)$ are defined over $K$. Fix a place $v \notin S$, write $K_v$ for the completion and
fix a $K$-embedding $\bar K \to \bar K_v$ of algebraic closures.

Let $b \in H^1(K,A_m)$ have localization $b_v \in H^1(K_v,A_m)$ with zero image in $H^1(K_v,A)$. Then $b_v$ lies
in the image of the local Kummer map $\delta_v \colon A(K_v) \to H^1(K_v,A_m)$ for multiplication by $m$.
For any $c_v \in A(K_v)$ with $\delta_v(c_v) = b_v$, the extension

$$K_v(m^{-1}c_v)/K_v$$

is unramified. Here $K_v(m^{-1}c_v)$ is the field generated over $K_v$ by the coordinates of all points
$Q \in A(\bar K_v)$ satisfying $mQ = c_v$.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md), for $S$, $m$, $A_m$ and localization
- [Kummer map](../../../../RepresentationTheory/group-cohomology/kummer-classes-in-first-galois-cohomology/kummer-map.md), for $\delta_v$ with discrete coefficients $A(\bar K_v)$
- [Finite unramified intermediate fields](../../../algebraic-number-theory/discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), relative to the valuation ring of $K_v$

## Proof depends on

- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for the degree and surjectivity of multiplication by $m$
- [Range of the Kummer map](../../../../RepresentationTheory/group-cohomology/kummer-classes-in-first-galois-cohomology/range-kummer-map.md), for the existence of $c_v$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for extending $c_v$ to a section
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for the finite étale fibre argument over the ring of $S$-integers
- [Extension of an isogeny to Néron models](../../../../AlgebraicGeometry/abelian-varieties/stable-faltings-height/raynaud-isogeny-estimate/extension-of-an-isogeny-to-neron-models.md), for finiteness and étaleness in the local case (item 3)
- [Finite unramified extensions with a prescribed residue field](../../../algebraic-number-theory/discriminants-ramification/maximal-unramified-subextension/exists-is-finite-unramified-residue-fiel.md), for realizing a splitting field of the reduced fibre as a residue field
- [Complete local rings are Henselian](../../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/of-is-adic-complete-maximal-ideal.md)
- [Residue-field algebra maps out of finite étale algebras lift uniquely](../../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/exists-unique-alg-hom-base-change-residu.md), for lifting the points of the special fibre to the ring of integers of the unramified extension

## Expansion

State and link the local analogue of the finite étale fibre argument: over the valuation ring $\mathcal{O}_v$ of
$K_v$, the fibre of multiplication by $m$ on the Néron model above the section extending $c_v$ is finite étale,
so its generic fibre has unramified splitting field $K_v(m^{-1}c_v)$ (Milne, proof of Proposition I.6.5, p. 76,
with Lemma I.6.1, p. 73).

## Sources

- J. S. Milne, [*Arithmetic Duality Theorems*](https://www.jmilne.org/math/Books/ADTnot.pdf), 2nd ed., BookSurge, 2006,
  Chapter I, §6, pp. 72–73 (conventions), and proof of Proposition 6.5, p. 76 (the local argument after making
  $A_m$ rational), which invokes Lemma 6.1, p. 73. Here $K$ is a number field.
