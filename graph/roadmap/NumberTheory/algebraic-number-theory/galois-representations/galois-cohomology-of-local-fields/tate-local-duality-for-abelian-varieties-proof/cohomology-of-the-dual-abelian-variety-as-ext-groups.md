# The Galois cohomology of the dual abelian variety as Ext groups

This node is still to be broken down. Let $F$ be a perfect field, $F^s$ a separable closure,
$A$ an [abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $F$
and $A^\vee$ its [dual abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md).
Write $H^r(F, A^\vee) = H^r(\operatorname{Gal}(F^s/F), A^\vee(F^s))$, and let $\operatorname{Ext}^r_F$ be formed in the category
$\mathrm{Gp}_F$ of commutative algebraic group schemes over $F$
([Ext groups of commutative algebraic groups](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md)).
Then there is a canonical isomorphism

$$H^r(F, A^\vee) \xrightarrow{\ \sim\ } \operatorname{Ext}^{r+1}_F(A, \mathbb{G}_m) \qquad \text{for all } r \ge 0.$$

In particular, when $F$ has characteristic $0$, $\operatorname{Ext}^1_F(A, \mathbb{G}_m) = A^\vee(F)$.

## Expansion

A good expansion has pages for:

- the Barsotti–Weil formula $A^\vee(F^s) = \operatorname{Ext}^1_{F^s}(A, \mathbb{G}_m)$, which Milne states on p. 40 and
  attributes to Serre, *Groupes algébriques et corps de classes*, 1959, VII, §3;
- the vanishing of $\operatorname{Ext}^r_{F^s}(A, \mathbb{G}_m)$ for $r \ge 2$, which Milne takes from Oort, 1966,
  Proposition 12.3, and of $\operatorname{Hom}_{F^s}(A, \mathbb{G}_m)$, because all maps from a projective variety to an affine
  variety are constant;
- the spectral sequence $H^r(\operatorname{Gal}(F^s/F), \operatorname{Ext}^s_{F^s}(A, \mathbb{G}_m)) \Rightarrow \operatorname{Ext}^{r+s}_F(A, \mathbb{G}_m)$
  (Milne, Proposition I.0.17, whose proof Milne refers to Milne, 1970a), which these facts make degenerate to the
  isomorphisms above, as in Milne's Lemma I.3.1.

## Depends on

- [Abelian scheme](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$
- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\mathrm{Gp}_F$, $\operatorname{Ext}^r_F$ and $H^r(F, -)$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, the Barsotti–Weil formula and Lemma 3.1, p. 40 (for an abelian variety $A$ over a perfect field
  $F$, a canonical isomorphism $H^r(F, A^t) \to \operatorname{Ext}^{r+1}_F(A, \mathbb{G}_m)$ for all $r \ge 0$), with its
  proof and the remark after it that $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = A^t(K)$ when $K$ has characteristic
  zero, p. 41; Proposition 0.17, p. 12. Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends with the entry of
  1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
