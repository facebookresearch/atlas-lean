# Ext groups of discrete modules over a profinite group and the Ext pairing

Let $G$ be a profinite group and $\mathrm{Mod}_G$ the category of discrete $G$-modules. For discrete $G$-modules $M$ and
$N$, $\operatorname{Ext}^r_G(M, N)$ is the group of homotopy classes of morphisms $M^\bullet \to N^\bullet$ of degree $r$, where
$M^\bullet$ is a resolution of $M$ by discrete $G$-modules and $N^\bullet$ a resolution of $N$ by injective discrete
$G$-modules; different resolutions give canonically isomorphic groups. Equivalently, $\operatorname{Ext}^r_G(M, -)$ is the
$r$-th right derived functor of $N \mapsto \operatorname{Hom}_G(M, N) \colon \mathrm{Mod}_G \to \mathrm{Ab}$. In particular
$\operatorname{Ext}^r_G(\mathbb{Z}, N) = H^r(G, N)$, the [cohomology](cohomology-with-discrete-coefficients.md) of $G$ with
coefficients in $N$.

Composition of such morphisms gives a canonical product

$$\operatorname{Ext}^r_G(N, P) \times \operatorname{Ext}^s_G(M, N) \to \operatorname{Ext}^{r+s}_G(M, P),$$

which for $r = s = 0$ is the composition $\operatorname{Hom}_G(N, P) \times \operatorname{Hom}_G(M, N) \to \operatorname{Hom}_G(M, P)$.
Taking $\mathbb{Z}$ as the first module and writing $M$ and $N$ for the other two, it becomes the *Ext pairing*

$$\operatorname{Ext}^r_G(M, N) \times H^s(G, M) \to H^{r+s}(G, N).$$

## Depends on

- [Cohomology of a profinite group with discrete coefficients](cohomology-with-discrete-coefficients.md), for discrete $G$-modules and $H^r(G, N)$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0, the subsection on extensions of $G$-modules, p. 4 (the definition of $\operatorname{Ext}^r_G(M, N)$ as the
  set of homotopy classes of morphisms $M^\bullet \to N^\bullet$ of degree $r$, for a resolution $M^\bullet$ of $M$ by
  $G$-modules and a resolution $N^\bullet$ of $N$ by injective $G$-modules; its description as the $r$th right derived
  functor of $N \mapsto \operatorname{Hom}_G(M, N) \colon \mathrm{Mod}_G \to \mathrm{Ab}$, so that
  $\operatorname{Ext}^r_G(\mathbb{Z}, N) = H^r(G, N)$; and the specialization of the composition product, with $M = \mathbb{Z}$ and
  $N$, $P$ renamed $M$, $N$, to the pairing $\operatorname{Ext}^r_G(M, N) \times H^s(G, M) \to H^{r+s}(G, N)$), with Chapter I,
  p. 2 (for a profinite group $G$, a $G$-module means a discrete $G$-module). Page numbers are those of the electronic version at
  that address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends
  with the entry of 1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
