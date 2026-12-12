# Tate local duality for abelian varieties over the real numbers

This node is still to be broken down. Let $G = \operatorname{Gal}(\mathbb{C}/\mathbb{R})$, let $A$ be an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $\mathbb{R}$ and
$A^\vee$ its [dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), and write
$\hat H^r$ for the [Tate cohomology groups](../../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md)
of $G$ and $M^* = \operatorname{Hom}(M, \mathbb{Q}/\mathbb{Z})$ for a finite group $M$.

1. **Duality.** For every integer $r$, the pair of pairings of Milne's Remark I.3.5, given by a Poincaré divisor on
   $A^\vee \times A$, defines a pairing of finite groups

    $$\hat H^r(G, A^\vee(\mathbb{C})) \times \hat H^{1-r}(G, A(\mathbb{C})) \to \hat H^2(G, \mathbb{C}^\times) \cong \tfrac12\mathbb{Z}/\mathbb{Z},$$

    and the induced map $\hat H^r(G, A^\vee(\mathbb{C})) \to \hat H^{1-r}(G, A(\mathbb{C}))^*$ is an isomorphism for every $r$.
2. **The group $\hat H^0$.** The identity component $A(\mathbb{R})^\circ$ of the real Lie group $A(\mathbb{R})$ is isomorphic to
   $(\mathbb{R}/\mathbb{Z})^{\dim A}$, the image of the norm map $A(\mathbb{C}) \to A(\mathbb{R})$ is $A(\mathbb{R})^\circ$, and
   $\hat H^0(G, A(\mathbb{C})) = \pi_0(A(\mathbb{R}))$, the group of connected components of $A(\mathbb{R})$.
3. **Its order.** $\# \pi_0(A(\mathbb{R})) \cdot 2^{\dim A} = \# A(\mathbb{R})_2$, where $A(\mathbb{R})_2$ is the kernel of
   multiplication by $2$, and $H^1(\mathbb{R}, A^\vee) \ne 0$ if and only if $\# A(\mathbb{R})_2 > 2^{\dim A}$.

This is the archimedean counterpart of
[Tate local duality for abelian varieties](tate-local-duality-for-abelian-varieties-theorem.md).

## Expansion

A good expansion has pages for:

- the pair of pairings of Milne's Remark I.3.5: with $Z(A)$ the group of zero-cycles of degree $0$ on $A_{\mathbb{C}}$ and
  $Y(A)$ the kernel of the sum map $Z(A) \to A(\mathbb{C})$, a Poincaré divisor $D$ on $A^\vee \times A$ and its transpose
  define pairings $Y(A^\vee) \times Z(A) \to \mathbb{C}^\times$ and $Y(A) \times Z(A^\vee) \to \mathbb{C}^\times$ that agree on
  $Y(A^\vee) \times Y(A)$ by a reciprocity law (Milne cites Lang, 1959, VI, §4, Theorem 10; compare
  [Lang's reciprocity law for divisors on a product](../../../arithmetic-geometry/cassels-tate-pairing/construction-of-the-cassels-tate-pairing/lang-reciprocity-law.md)),
  and the augmented cup-products of a pair of pairings (Milne, Proposition I.0.12, whose proof Milne refers to Lang, 1966,
  Chapter V);
- the nondegeneracy: the diagram of Milne's Remark I.3.7 from the sequences $0 \to A_2 \to A \xrightarrow{2} A \to 0$ and
  $0 \to A^\vee_2 \to A^\vee \xrightarrow{2} A^\vee \to 0$, whose middle map is an isomorphism by
  [Tate duality for the real numbers](tate-duality-for-the-real-numbers.md), and whose ends show that the map of 1 is
  injective and surjective for all $r$;
- item 2, from $A(\mathbb{R})^\circ$ being a connected, commutative, compact real Lie group of dimension $\dim A$, the
  continuity of the norm map, the compactness and connectedness of $A(\mathbb{C})$, and the finite index of $2A(\mathbb{R})$ in
  $A(\mathbb{R})$;
- item 3, from the exact sequence $0 \to (A(\mathbb{R})^\circ)_2 \to A(\mathbb{R})_2 \to \pi_0(A(\mathbb{R})) \to 0$.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$ and the Poincaré bundle (its item 1)
- [Tate cohomology groups of a finite group](../../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), for $\hat H^r(G, -)$
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/local-class-field-theory-cohomology.md), for $H^2(G, \mathbb{C}^\times) \cong \tfrac12\mathbb{Z}/\mathbb{Z}$ (its item 2)

## Proof depends on

- [Tate duality for the real numbers](tate-duality-for-the-real-numbers.md), for the duality of $A_2(\mathbb{C})$ and $A^\vee_2(\mathbb{C})$
- [The long exact Tate cohomology sequence of a finite group](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-tate-cohomology-sequence-of-a-finite-group.md), for the rows of the diagram

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, Remark 3.7, p. 46 (for $G = \operatorname{Gal}(\mathbb{C}/\mathbb{R})$ and $A$ an abelian variety over
  $\mathbb{R}$, the pair of pairings of (3.5) defines a pairing of finite groups
  $H^r_T(G, A^t(\mathbb{C})) \times H^{1-r}_T(G, A(\mathbb{C})) \to H^2_T(G, \mathbb{C}^\times) \simeq \frac12\mathbb{Z}/\mathbb{Z}$ for every integer
  $r$, shown to be nondegenerate by a diagram given there; the remark then obtains
  $H^0_T(G, A) = \pi_0(A(\mathbb{R}))$ and $[\pi_0(A)] \cdot 2^{\dim(A)} = [A(\mathbb{R})_2]$, so that $H^1(\mathbb{R}, A^t) \ne 0$
  exactly when $[A(\mathbb{R})_2] > 2^{\dim(A)}$); Remark 3.5, p. 44, the pair of pairings; §0, Proposition 0.12, p. 8; §2,
  Theorem 2.13 (a), p. 35. Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends with the entry of
  1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
