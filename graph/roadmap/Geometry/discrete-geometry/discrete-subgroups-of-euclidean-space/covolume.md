# Covolume of a lattice

Let $E$ be a normed abelian group with a $\sigma$-algebra and a measure $\mu$ on it, and let
$L \subseteq E$ be a $\mathbb{Z}$-submodule (an additive subgroup), acting on $E$ by translation.
A *fundamental domain* of $L$ for $\mu$ is a $\mu$-null-measurable set $F \subseteq E$ such that
for $\mu$-almost every $x \in E$ some translate $v + x$, $v \in L$, lies in $F$, and the translates
$v + F$, $v \in L$, pairwise meet in $\mu$-null sets.

The *covolume* of $L$ for $\mu$ is the real number

$$\operatorname{covol}_\mu(L) = \mu(F_0),$$

where $F_0$ is one fundamental domain of $L$ for $\mu$, fixed by choice, if $L$ has one, with the
conventions that $\operatorname{covol}_\mu(L) = 0$ when $L$ has no fundamental domain and when
$\mu(F_0) = \infty$.

For a lattice and a Haar measure the choice does not matter: every fundamental domain has measure
equal to the covolume
([The covolume is the measure of any fundamental domain](covolume-eq-measure-fundamental-domain.md)).

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Definition 5 (called the determinant there: the volume of the fundamental
  parallelepiped of a basis).
