# Tate local duality for abelian varieties

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure and $G = \operatorname{Gal}(\bar K/K)$, let $A$ be an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ and $A^\vee$
its [dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), and write
$H^r(K, A) = H^r(G, A(\bar K))$. The groups $A(K)$ and $A^\vee(K)$ carry the topology given by that of $K$; for an abelian
group $M$ with a topology, $M^* = \operatorname{Hom}_{\mathrm{cts}}(M, \mathbb{Q}/\mathbb{Z})$ is the group of continuous characters of
finite order, and $M$ is of cofinite type if it is torsion and its kernel of multiplication by $m$ is finite for every
integer $m \ge 1$. Let $\alpha^r(K, A) \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m) \to H^{2-r}(K, A)^*$ be the maps of
[the local duality maps of an abelian variety](tate-local-duality-for-abelian-varieties-proof/local-duality-maps-of-an-abelian-variety.md).

1. **The duality maps.** $\alpha^1(K, A)$ is an isomorphism of compact groups
   $\operatorname{Ext}^1_K(A, \mathbb{G}_m) \to H^1(K, A)^*$, and $\alpha^2(K, A)$ is an isomorphism of torsion groups of cofinite
   type $\operatorname{Ext}^2_K(A, \mathbb{G}_m) \to A(K)^*$. For $r \ne 1, 2$, $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ and
   $H^{2-r}(K, A)$ are both zero.
2. **The duality.** Replacing $\operatorname{Ext}^{r+1}_K(A, \mathbb{G}_m)$ by $H^r(K, A^\vee)$ through the isomorphisms of
   [the Galois cohomology of the dual abelian variety as Ext groups](tate-local-duality-for-abelian-varieties-proof/cohomology-of-the-dual-abelian-variety-as-ext-groups.md)
   gives a canonical pairing

    $$H^r(K, A^\vee) \times H^{1-r}(K, A) \to \mathbb{Q}/\mathbb{Z},$$

    which induces an isomorphism of compact groups $A^\vee(K) \to H^1(K, A)^*$ (the case $r = 0$) and an isomorphism of
    discrete groups of cofinite type $H^1(K, A^\vee) \to A(K)^*$ (the case $r = 1$). For $r \ne 0, 1$, the groups
    $H^r(K, A)$ and $H^r(K, A^\vee)$ are zero.

Milne's Remark I.3.7 extends the duality to $K = \mathbb{R}$:
[Tate local duality for abelian varieties over the real numbers](tate-local-duality-for-abelian-varieties-over-the-real-numbers.md).

## Remarks

The source's claims beyond the statement above. Milne notes an alternative way to define the pairings
$H^r(K, A^t) \times H^{1-r}(K, A) \to H^2(K, \mathbb{G}_m)$ of (3.4), and says that these can be shown to agree with
those of (3.4) up to sign, by checking that each is compatible with the pairings
$H^r(K, A^t_n) \times H^{2-r}(K, A_n) \to H^2(K, \mathbb{G}_m)$ defined by the $e_n$-pairing $A^t_n \times A_n \to \mathbb{G}_m$
(Milne, Remark I.3.5, p. 44).

## Depends on

- [The local duality maps of an abelian variety](tate-local-duality-for-abelian-varieties-proof/local-duality-maps-of-an-abelian-variety.md), for $\alpha^r(K, A)$
- [The Galois cohomology of the dual abelian variety as Ext groups](tate-local-duality-for-abelian-varieties-proof/cohomology-of-the-dual-abelian-variety-as-ext-groups.md), for $H^r(K, A^\vee) \cong \operatorname{Ext}^{r+1}_K(A, \mathbb{G}_m)$, which defines the pairing of item 2
- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\operatorname{Ext}^r_K$ and $H^r(K, -)$
- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$

## Proof depends on

- [Injectivity of the local duality map of an abelian variety](tate-local-duality-for-abelian-varieties-proof/injectivity-of-the-local-duality-map.md), for the injectivity of $\alpha^1(K, A)$ and of the maps $A^\vee(K)^{(n)} \to (H^1(K, A)_n)^*$
- [The local duality of an abelian variety and of its n-torsion](tate-local-duality-for-abelian-varieties-proof/local-duality-of-an-abelian-variety-and-of-its-n-torsion.md), for the diagram, whose case $r = 0$ gives the vanishing of $H^2(K, A)$ and whose surjectivity gives that of $\alpha^2(K, A)$
- [Cohomological dimension and finiteness for p-adic fields](cohomological-dimension-of-p-adic-fields.md), for $\operatorname{cd}(G) = 2$, which gives $H^r(K, A) = 0$ for $r > 2$
- [The orders of the groups in the local duality of an abelian variety](tate-local-duality-for-abelian-varieties-proof/orders-in-the-local-duality-of-an-abelian-variety.md), for the comparison of orders
- [The Galois cohomology of the dual abelian variety as Ext groups](tate-local-duality-for-abelian-varieties-proof/cohomology-of-the-dual-abelian-variety-as-ext-groups.md), for the vanishing of $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ for $r \ne 1, 2$ and the identification of $\alpha^2(K, A)$ with a map $H^1(K, A^\vee) \to A(K)^*$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3: Theorem 3.2, p. 41 (for $K$ of characteristic zero, $\alpha^1(K, A)$ is an isomorphism of compact
  groups $\operatorname{Ext}^1_K(A, \mathbb{G}_m) \to H^1(K, A)^*$, $\alpha^2(K, A)$ is an isomorphism of torsion groups of
  cofinite type $\operatorname{Ext}^2_K(A, \mathbb{G}_m) \to A(K)^*$, and $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ and
  $H^{2-r}(K, A)$ vanish for $r \ne 1, 2$), with its proof, pp. 42–43; Corollary 3.4, p. 43 (for $K$ of characteristic zero,
  a canonical pairing $H^r(K, A^t) \times H^{1-r}(K, A) \to \mathbb{Q}/\mathbb{Z}$ inducing an isomorphism of compact groups
  $A^t(K) \to H^1(K, A)^*$ for $r = 0$ and an isomorphism of discrete groups of cofinite type
  $H^1(K, A^t) \to A(K)^*$ for $r = 1$, with $H^r(K, A)$ and $H^r(K, A^t)$ zero for $r \ne 0, 1$), with its
  proof, p. 44 (by Lemma 3.1, $H^{r-1}(K, A^t)$ may replace $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ in the statement of the
  theorem); Remark 3.5, p. 44; Remark 3.7, p. 46 (the duality of (3.4) extends, almost trivially, to archimedean local
  fields); §2, p. 26, and Notations and Conventions, p. vii, for $K$, $M^*$, groups of cofinite type
  and the finite extensions of $\mathbb{Q}_p$ among the local fields. Page numbers are those of the electronic version at
  that address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends
  with the entry of 1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
- Milne's Notes to Chapter I, §3, p. 48, describe the duality between $H^1(K, A^t)$ and $H^1(K, A)$ in (3.4) as the
  first major theorem of the subject, referring to Tate 1957/58, and cite J. Tate, *WC-groups over p-adic fields*, Séminaire
  Bourbaki, Exposé 156 (1957/58); attribution only, not read.
