# Endomorphisms of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a Noetherian local ring and $E$ an
[injective hull](injective-hull.md) of $\kappa$. Then the ring $\operatorname{Hom}_R(E, E)$ is
canonically isomorphic to the $\mathfrak m$-adic completion $\widehat R = \varprojlim_n R/\mathfrak m^n$.

## Proof sketch

Write $E = \bigcup_n E_n$ with $E_n = \{x \in E : \mathfrak m^n x = 0\}$, the injective hull of
$\kappa$ over $R/\mathfrak m^n$. Over the Artinian ring $R/\mathfrak m^n$ one has
$\operatorname{Hom}(E_n, E_n) = R/\mathfrak m^n$, and $\operatorname{Hom}_R(E, E) =
\varprojlim_n \operatorname{Hom}_R(E_n, E_n)$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings; the $\mathfrak m$-adic completion of a local ring. It also links, under Proof depends on, the results its proof uses that have no page of their own: the description $E = \bigcup_n E[\mathfrak m^n]$ with $E[\mathfrak m^n]$ the injective hull of $\kappa$ over $R/\mathfrak m^n$ (Stacks Lemmas 47.7.1 and 47.7.3); the Artinian case $\operatorname{Hom}(E_n, E_n) = R/\mathfrak m^n$.

## Depends on

- [Injective hull of a module](injective-hull.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemmas 47.7.3 and
  47.7.5, <https://stacks.math.columbia.edu/tag/08Z1>.
