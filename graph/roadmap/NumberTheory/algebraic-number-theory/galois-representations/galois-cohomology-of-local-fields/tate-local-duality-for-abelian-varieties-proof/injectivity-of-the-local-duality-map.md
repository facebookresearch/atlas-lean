# Injectivity of the local duality map of an abelian variety

Let $K$ be a finite extension of $\mathbb{Q}_p$, $A$ an
[abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$, and
$\alpha^r(K, A) \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m) \to H^{2-r}(K, A)^*$ the maps of
[the local duality maps of an abelian variety](local-duality-maps-of-an-abelian-variety.md), with $M^*$ as there. For an
abelian group $M$, $M_n$ and $M^{(n)}$ are the kernel and the cokernel of multiplication by $n$, and $M_{\mathrm{tors}}$ is
its torsion subgroup.

1. For all $r$ and all $n \ge 1$, the map
   $\alpha^r(K, A)^{(n)} \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m)^{(n)} \to \bigl(H^{2-r}(K, A)_n\bigr)^*$ is an injective map of
   finite groups, and in the limit

    $$\varprojlim_n \alpha^r(K, A)^{(n)} \colon \varprojlim_n \operatorname{Ext}^r_K(A, \mathbb{G}_m)^{(n)} \to \bigl(H^{2-r}(K, A)_{\mathrm{tors}}\bigr)^*$$

    is injective.
2. $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = \varprojlim_n \operatorname{Ext}^1_K(A, \mathbb{G}_m)^{(n)}$, and
   $\alpha^1(K, A) \colon \operatorname{Ext}^1_K(A, \mathbb{G}_m) \to H^1(K, A)^*$ is injective.

## Depends on

- [The local duality maps of an abelian variety](local-duality-maps-of-an-abelian-variety.md), for $\alpha^r(K, A)$
- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\operatorname{Ext}^r_K$ and $H^r(K, -)$

## Proof depends on

- [The local duality of an abelian variety and of its n-torsion](local-duality-of-an-abelian-variety-and-of-its-n-torsion.md), for the diagram and the isomorphisms $\alpha^r(K, A_n)$
- [The Galois cohomology of the dual abelian variety as Ext groups](cohomology-of-the-dual-abelian-variety-as-ext-groups.md), for $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = A^\vee(K)$
- [Mattuck's theorem: the points of an abelian variety over a p-adic field contain an open subgroup isomorphic to $\mathcal O_K^d$](../../../../../AlgebraicGeometry/abelian-varieties/abelian-varieties-over-local-fields/mattuck-s-theorem.md), applied to $A^\vee$, for $A^\vee(K) = A^\vee(K)^\wedge$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, proof of Theorem 3.2, p. 42 (from the diagram, each $\alpha^r(K, A)^{(n)} \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m)^{(n)} \to (H^{2-r}(K, A)_n)^*$
  is an injective map of finite groups for all $r$, and so is the limit map $\varprojlim \alpha^r(K, A)^{(n)} \colon \varprojlim \operatorname{Ext}^r_K(A, \mathbb{G}_m)^{(n)} \to (H^{2-r}(K, A)_{\mathrm{tors}})^*$;
  since $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = A^t(K)$, the lemma gives
  $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = \varprojlim \operatorname{Ext}^1_K(A, \mathbb{G}_m)^{(n)}$, whence the injectivity of
  $\alpha^1(K, A)$), with Lemma 3.3, p. 41. Page numbers are those of the electronic version at that
  address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends with
  the entry of 1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
