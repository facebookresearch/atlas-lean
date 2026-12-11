# The local duality maps of an abelian variety

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure and $G = \operatorname{Gal}(\bar K/K)$.
Let $A$ be an [abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$,
$n \ge 1$ an integer and $A_n$ the kernel of multiplication by $n$ on $A$, and write $H^s(K, N) = H^s(G, N(\bar K))$.
For an abelian group $M$ with a topology, $M^* = \operatorname{Hom}_{\mathrm{cts}}(M, \mathbb{Q}/\mathbb{Z})$ is the group of
continuous characters of finite order of $M$. Let
$\operatorname{inv} \colon H^2(K, \mathbb{G}_m) = H^2(G, \bar K^\times) \to \mathbb{Q}/\mathbb{Z}$ be the invariant map of
[local class field theory](../../../../p-adic-numbers/local-class-field-theory-cohomology.md) (its item 2).

For $N = A$ or $N = A_n$ and every $r \ge 0$, the canonical pairing

$$\operatorname{Ext}^r_K(N, \mathbb{G}_m) \times H^{2-r}(K, N) \to H^2(K, \mathbb{G}_m)$$

of [Ext groups of commutative algebraic groups](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md),
followed by $\operatorname{inv}$, defines the canonical map

$$\alpha^r(K, N) \colon \operatorname{Ext}^r_K(N, \mathbb{G}_m) \to H^{2-r}(K, N)^*.$$

Here $H^0(K, A) = A(K)$ carries the topology given by that of $K$.

## Depends on

- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\operatorname{Ext}^r_K$ and the pairing with Galois cohomology
- [Abelian scheme](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the invariant map $H^2(K, \mathbb{G}_m) \cong \mathbb{Q}/\mathbb{Z}$ (its item 2)
- [Cohomology of a profinite group with discrete coefficients](../../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for Galois cohomology

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, p. 41, the canonical pairing (0.16) $\operatorname{Ext}^r_K(A, \mathbb{G}_m) \times H^{2-r}(K, A) \to H^2(K, \mathbb{G}_m)$,
  the isomorphism $\operatorname{inv}_G$ (1.6b) and the canonical map $\alpha^r(K, A)$ ("Therefore there is a canonical map
  $\alpha^r(K, A) \colon \operatorname{Ext}^r_K(A, \mathbb{G}_m) \to H^{2-r}(K, A)^*$"), with the topology that
  $\operatorname{Ext}^1_K(A, \mathbb{G}_m) = A^t(K)$ acquires from that of $K$; p. 42, the map $\alpha^r(K, A_n)$ in the
  diagram at the start of the proof of Theorem 3.2; §3, p. 40, and §2, p. 26, the notation ($K$ a nonarchimedean local
  field with finite residue field, $G = \operatorname{Gal}(K^s/K)$), with Theorem 3.2, p. 41, for $K$ of characteristic $0$;
  Notations and Conventions, p. vii, the dual $M^* = \operatorname{Hom}_{\mathrm{cts}}(M, \mathbb{Q}/\mathbb{Z})$ and the
  finite extensions of $\mathbb{Q}_p$ among the local fields. Page numbers are those of the electronic version at that
  address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history ends "01.07.2006.
  Minor corrections; reformatted for reprinting."; the BookSurge paperback was not read.
