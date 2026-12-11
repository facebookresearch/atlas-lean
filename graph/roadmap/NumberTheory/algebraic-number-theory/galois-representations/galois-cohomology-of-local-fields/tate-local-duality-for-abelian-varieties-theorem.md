# Tate local duality for abelian varieties

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure and $G = \operatorname{Gal}(\bar K/K)$, let $A$ be an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ and $A^\vee$
its [dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), and write
$H^r(K, A) = H^r(G, A(\bar K))$. The groups $A(K)$ and $A^\vee(K)$ carry the topology given by that of $K$; for an abelian
group $M$ with a topology, $M^* = \operatorname{Hom}_{\mathrm{cts}}(M, \mathbb{Q}/\mathbb{Z})$ is the group of continuous characters of
finite order, and $M$ is of cofinite type if it is torsion and its kernel of multiplication by $m$ is finite for every
integer $m \ge 1$. Let $\alpha^r(K, A) \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m) \to H^{2-r}(K, A)^*$ be the maps of
[the local duality maps of an abelian variety](proof-of-tate-local-duality-for-abelian-varieties/local-duality-maps-of-an-abelian-variety.md).

1. **The duality maps.** $\alpha^1(K, A)$ is an isomorphism of compact groups
   $\operatorname{Ext}^1_K(A, \mathbb{G}_m) \to H^1(K, A)^*$, and $\alpha^2(K, A)$ is an isomorphism of torsion groups of cofinite
   type $\operatorname{Ext}^2_K(A, \mathbb{G}_m) \to A(K)^*$. For $r \ne 1, 2$, $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ and
   $H^{2-r}(K, A)$ are both zero.
2. **The duality.** Replacing $\operatorname{Ext}^{r+1}_K(A, \mathbb{G}_m)$ by $H^r(K, A^\vee)$ through the isomorphisms of
   [the Galois cohomology of the dual abelian variety as Ext groups](proof-of-tate-local-duality-for-abelian-varieties/cohomology-of-the-dual-abelian-variety-as-ext-groups.md)
   gives a canonical pairing

    $$H^r(K, A^\vee) \times H^{1-r}(K, A) \to \mathbb{Q}/\mathbb{Z},$$

    which induces an isomorphism of compact groups $A^\vee(K) \to H^1(K, A)^*$ (the case $r = 0$) and an isomorphism of
    discrete groups of cofinite type $H^1(K, A^\vee) \to A(K)^*$ (the case $r = 1$). For $r \ne 0, 1$, the groups
    $H^r(K, A)$ and $H^r(K, A^\vee)$ are zero.

Milne's Remark I.3.7 extends the duality to $K = \mathbb{R}$:
[Tate local duality for abelian varieties over the real numbers](tate-local-duality-for-abelian-varieties-over-the-real-numbers.md).

## Remarks

The source's claims beyond the statement above. "There is an alternative approach to defining the pairings
$H^r(K, A^t) \times H^{1-r}(K, A) \to H^2(K, \mathbb{G}_m)$ of (3.4)." "It is possible to show that these pairings agree with
those in (3.4) (up to sign) by checking that each is compatible with the pairings
$H^r(K, A^t_n) \times H^{2-r}(K, A_n) \to H^2(K, \mathbb{G}_m)$ defined by the $e_n$-pairing $A^t_n \times A_n \to \mathbb{G}_m$."
(Milne, Remark I.3.5, p. 44.)

## Depends on

- [The local duality maps of an abelian variety](proof-of-tate-local-duality-for-abelian-varieties/local-duality-maps-of-an-abelian-variety.md), for $\alpha^r(K, A)$
- [The Galois cohomology of the dual abelian variety as Ext groups](proof-of-tate-local-duality-for-abelian-varieties/cohomology-of-the-dual-abelian-variety-as-ext-groups.md), for $H^r(K, A^\vee) \cong \operatorname{Ext}^{r+1}_K(A, \mathbb{G}_m)$, which defines the pairing of item 2
- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\operatorname{Ext}^r_K$ and $H^r(K, -)$
- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$

## Proof depends on

- [Injectivity of the local duality map of an abelian variety](proof-of-tate-local-duality-for-abelian-varieties/injectivity-of-the-local-duality-map.md), for the injectivity of $\alpha^1(K, A)$ and of the maps $A^\vee(K)^{(n)} \to (H^1(K, A)_n)^*$
- [The local duality of an abelian variety and of its n-torsion](proof-of-tate-local-duality-for-abelian-varieties/local-duality-of-an-abelian-variety-and-of-its-n-torsion.md), for the diagram, whose case $r = 0$ gives the vanishing of $H^2(K, A)$ and whose surjectivity gives that of $\alpha^2(K, A)$
- [Cohomological dimension and finiteness for p-adic fields](cohomological-dimension-of-p-adic-fields.md), for $\operatorname{cd}(G) = 2$, which gives $H^r(K, A) = 0$ for $r > 2$
- [The orders of the groups in the local duality of an abelian variety](proof-of-tate-local-duality-for-abelian-varieties/orders-in-the-local-duality-of-an-abelian-variety.md), for the comparison of orders
- [The Galois cohomology of the dual abelian variety as Ext groups](proof-of-tate-local-duality-for-abelian-varieties/cohomology-of-the-dual-abelian-variety-as-ext-groups.md), for the vanishing of $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ for $r \ne 1, 2$ and the identification of $\alpha^2(K, A)$ with a map $H^1(K, A^\vee) \to A(K)^*$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3: Theorem 3.2, p. 41 ("If $K$ has characteristic zero, then $\alpha^1(K, A)$ is an isomorphism of compact
  groups $\operatorname{Ext}^1_K(A, \mathbb{G}_m) \to H^1(K, A)^*$ and $\alpha^2(K, A)$ is an isomorphism of torsion groups of
  cofinite type $\operatorname{Ext}^2_K(A, \mathbb{G}_m) \to A(K)^*$. For $r \ne 1, 2$, $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ and
  $H^{2-r}(K, A)$ are both zero."), with its proof, pp. 42–43; Corollary 3.4, p. 43 ("If $K$ has characteristic zero,
  then there is a canonical pairing $H^r(K, A^t) \times H^{1-r}(K, A) \to \mathbb{Q}/\mathbb{Z}$, which induces an isomorphism of
  compact groups $A^t(K) \to H^1(K, A)^*$ (case $r = 0$) and an isomorphism of discrete groups of cofinite-type
  $H^1(K, A^t) \to A(K)^*$ (case $r = 1$). For $r \ne 0, 1$, the groups $H^r(K, A)$ and $H^r(K, A^t)$ are zero."), with its
  proof, p. 44 ("Lemma 3.1 allows us to replace $\operatorname{Ext}^r_K(A, \mathbb{G}_m)$ in the statement of the theorem with
  $H^{r-1}(K, A^t)$"); Remark 3.5, p. 44; Remark 3.7, p. 46 ("The duality in (3.4) extends in a rather trivial fashion to
  archimedean local fields"); §2, p. 26, and Notations and Conventions, p. vii, for $K$, $M^*$, groups of cofinite type
  and the finite extensions of $\mathbb{Q}_p$ among the local fields. Page numbers are those of the electronic version at
  that address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history ends
  "01.07.2006. Minor corrections; reformatted for reprinting."; the BookSurge paperback was not read.
- Milne's Notes to Chapter I, §3, p. 48, say that the duality between $H^1(K, A^t)$ and $H^1(K, A)$ in (3.4) "was the
  first major theorem of the subject (see Tate 1957/58)", citing J. Tate, *WC-groups over p-adic fields*, Séminaire
  Bourbaki, Exposé 156 (1957/58); attribution only, not read.
