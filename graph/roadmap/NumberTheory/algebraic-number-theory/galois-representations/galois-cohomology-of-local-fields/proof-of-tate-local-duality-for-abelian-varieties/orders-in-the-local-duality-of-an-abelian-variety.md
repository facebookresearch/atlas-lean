# The orders of the groups in the local duality of an abelian variety

Let $K$ be a finite extension of $\mathbb{Q}_p$ and $G = \operatorname{Gal}(\bar K/K)$, let $A$ be an
[abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ and $A^\vee$
its [dual abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), and let $n \ge 1$, with
$H^r(K, A) = H^r(G, A(\bar K))$. For an abelian group $M$, $M_n$ and $M^{(n)}$ are the kernel and the cokernel of
multiplication by $n$. Then the following groups are finite, and

$$\# H^1(K, A)_n = \# A^\vee(K)^{(n)}, \qquad \# H^1(K, A^\vee)_n = \# A(K)^{(n)}.$$

## Depends on

- [Abelian scheme](../../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for $A^\vee$
- [Cohomology of a profinite group with discrete coefficients](../../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for $H^r(G, -)$

## Proof depends on

- [Local Euler characteristic formula](../local-euler-characteristic-formula.md), for the Euler characteristics of $A_n(\bar K)$ and $A^\vee_n(\bar K)$
- [Local Tate duality](../local-tate-duality.md), for the duality of the finite $G$-modules $A_n(\bar K)$ and $A^\vee_n(\bar K)$
- [Mattuck's theorem: the points of an abelian variety over a p-adic field contain an open subgroup isomorphic to $\mathcal O_K^d$](../../../../../AlgebraicGeometry/abelian-varieties/abelian-varieties-over-local-fields/mattuck-s-theorem.md), for $A$ and $A^\vee$
- [Dual abelian variety](../../../../../AlgebraicGeometry/abelian-varieties/dual-abelian-variety.md), for the identification of $A^\vee_n$ with the Cartier dual of $A_n$ (its item 3), and biduality (its item 4), for the interchange of $A$ and $A^\vee$
- [Isogenies of abelian schemes](../../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $n$ on $A$
- [The long exact cohomology sequence](../../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md), for the cohomology sequence of $0 \to A_n(\bar K) \to A(\bar K) \xrightarrow{n} A(\bar K) \to 0$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §3, proof of Theorem 3.2, p. 43 ("Let $M = A_n(K^s)$ and $M^D = A^t_n(K^s)$. Then (2.8) shows that
  $\chi(G, M) = (R : nR)^{-2d} = \chi(G, M^D)$, where $d$ is the dimension of $A$, and (3.3) shows that
  $[A(K)^{(n)}]/[A(K)_n] = (R : nR)^d = [A^t(K)^{(n)}]/[A^t(K)_n]$. From the cohomology sequence of
  $0 \to M \to A(K^s) \xrightarrow{n} A(K^s) \to 0$ we find …"; "this can be rewritten as
  $[H^1(G, A)_n] = (R : nR)^d [A^t(K)_n] = [A^t(K)^{(n)}]$"; "The above calculation with $A$ and $A^t$ interchanged shows
  that $[H^1(K, A^t)_n] = [A(K)^{(n)}]$ for all $n$"); §2, the definition of $\chi(G, M)$ and Theorem 2.8, p. 31;
  Notations and Conventions, p. vii, $[M]$ the order of a finite group $M$. Page numbers are those of the electronic
  version at that address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history
  ends "01.07.2006. Minor corrections; reformatted for reprinting."; the BookSurge paperback was not read.
