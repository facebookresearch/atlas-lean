# The local duality of an abelian variety and of its n-torsion

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure and $G = \operatorname{Gal}(\bar K/K)$; let $A$ be an
[abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$, $n \ge 1$ an
integer and $A_n$ the kernel of multiplication by $n$ on $A$. For an abelian group $M$, $M_n$ and $M^{(n)}$ are the kernel
and the cokernel of multiplication by $n$ on $M$, and $M^*$ is as in
[the local duality maps of an abelian variety](local-duality-maps-of-an-abelian-variety.md), whose maps
$\alpha^r(K, A)$ and $\alpha^r(K, A_n)$ are used here.

1. For every $r$, the map $\alpha^r(K, A_n) \colon \operatorname{Ext}^r_K(A_n, \mathbb{G}_m) \to H^{2-r}(K, A_n)^*$ is an
   isomorphism of finite groups.
2. For every $r \ge 0$, the exact sequence $0 \to A_n \to A \xrightarrow{n} A \to 0$ gives the exact rows of the diagram

    $$\begin{CD}
    0 @>>> \operatorname{Ext}^r_K(A, \mathbb{G}_m)^{(n)} @>>> \operatorname{Ext}^r_K(A_n, \mathbb{G}_m) @>>> \operatorname{Ext}^{r+1}_K(A, \mathbb{G}_m)_n @>>> 0 \\
    @. @VV{\alpha^r(K, A)^{(n)}}V @VV{\alpha^r(K, A_n)}V @VV{\alpha^{r+1}(K, A)_n}V @. \\
    0 @>>> \bigl(H^{2-r}(K, A)_n\bigr)^* @>>> H^{2-r}(K, A_n)^* @>>> \bigl(H^{1-r}(K, A)^{(n)}\bigr)^* @>>> 0
    \end{CD}$$

    and the diagram commutes, possibly only up to sign (Milne's convention for commutative diagrams).

## Depends on

- [The local duality maps of an abelian variety](local-duality-maps-of-an-abelian-variety.md), for $\alpha^r(K, A)$ and $\alpha^r(K, A_n)$
- [Ext groups of commutative algebraic groups and their pairing with Galois cohomology](../../../../../AlgebraicGeometry/group-schemes/ext-groups-of-commutative-algebraic-groups.md), for $\operatorname{Ext}^r_K$ and $H^r(K, -)$
- [Abelian scheme](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field

## Proof depends on

- [Ext groups of a finite group scheme into the multiplicative group](../../../../../AlgebraicGeometry/group-schemes/ext-of-a-finite-group-scheme-into-the-multiplicative-group.md), for $\operatorname{Ext}^r_K(A_n, \mathbb{G}_m) \cong \operatorname{Ext}^r_G(A_n(\bar K), \bar K^\times)$
- [Local Tate duality](../local-tate-duality.md), for local duality of the finite $G$-module $A_n(\bar K)$, in Milne's form (Theorem I.2.1), which Milne's Corollary I.2.3 turns into the cup-product form there
- [Isogenies of abelian schemes](../../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $n$ on $A$
- [The long exact cohomology sequence](../../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md), for the bottom row

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, the diagram at the start of the proof of Theorem 3.2 and the sentences after it, p. 42 ("From
  $0 \to A_n \to A \xrightarrow{n} A \to 0$ we get the rows of the following diagram"; "As is explained in (0.18),
  $\operatorname{Ext}^r_K(A_n, \mathbb{G}_m) \simeq \operatorname{Ext}^r_G(A_n(K^s), K^{s\times})$ for all $r$, and if we take
  $\alpha^r(G, A_n)$ to be the map $\alpha^r(G, A_n(K^s))$ of §2, then it is clear that the diagram commutes. As
  $\alpha^r(G, A_n)$ is an isomorphism of finite groups for all $r$, …"); §2, Theorem 2.1, pp. 26–28, and Corollary 2.3,
  p. 28; Notations and Conventions, pp. vii–viii, $M_m$, $M^{(m)}$, $M^*$, and the convention that a diagram said to
  commute "may only commute up to sign". Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history ends "01.07.2006. Minor corrections;
  reformatted for reprinting."; the BookSurge paperback was not read.
