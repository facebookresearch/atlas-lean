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
  Chapter I, §0, "Extensions of $G$-modules", p. 4 ("For $G$-modules $M$ and $N$, define $\operatorname{Ext}^r_G(M, N)$ to be the
  set of homotopy classes of morphisms $M^\bullet \to N^\bullet$ of degree $r$, where $M^\bullet$ is any resolution of $M$ by
  $G$-modules and $N^\bullet$ is any resolution of $N$ by injective $G$-modules"; "$\operatorname{Ext}^r_G(M, -)$ is the $r$th right
  derived functor of $N \mapsto \operatorname{Hom}_G(M, N) \colon \mathrm{Mod}_G \to \mathrm{Ab}$. In particular,
  $\operatorname{Ext}^r_G(\mathbb{Z}, N) = H^r(G, N)$"; "When we take $M = \mathbb{Z}$, and replace $N$ and $P$ with $M$ and $N$, the
  pairing becomes $\operatorname{Ext}^r_G(M, N) \times H^s(G, M) \to H^{r+s}(G, N)$"), with Chapter I, p. 2 ("when $G$ is a
  profinite group, “$G$-module” will mean “discrete $G$-module”"). Page numbers are those of the electronic version at
  that address (SHA-256 2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose history ends
  "01.07.2006. Minor corrections; reformatted for reprinting."; the BookSurge paperback was not read.
