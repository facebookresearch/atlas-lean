# Cohomology in positive degrees is torsion

Let $G$ be a profinite group, $U$ an open subgroup and $n$ an integer, and assume that $G$ is finite or $n \ge 1$;
here $\hat H^n(G, A) = H^n(G, A)$ for $n \ge 1$ ([cohomology](cohomology-with-discrete-coefficients.md)), and
$\hat H^n$ is [Tate cohomology](../../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md) when $G$ is
finite. Then for every discrete $G$-module $A$ with $\hat H^n(U, A) = 0$,

$$
(G : U)\, \hat H^n(G, A) = 0.
$$

In particular, if $G$ is finite, then $\hat H^n(G, A)$ is annihilated by the order of $G$, and it is finite if
moreover $A$ is finitely generated as a $\mathbb{Z}$-module. Consequently, for every profinite group $G$ and every
discrete $G$-module $A$, the groups $H^n(G, A)$, $n \ge 1$, are torsion groups.

## Depends on

- [Cohomology of a profinite group with discrete coefficients](cohomology-with-discrete-coefficients.md), for
  $H^n(G, A)$
- [Finitely generated module](../../../../../RingTheory/modules/finitely-generated-module.md), for $A$ finitely generated as a $\mathbb{Z}$-module
- [Tate cohomology groups of a finite group](../../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md),
  for $\hat H^n(G, A)$ when $G$ is finite

## Proof depends on

- [Corestriction after restriction](change-of-group/corestriction-after-restriction.md), for
  $\operatorname{cor} \circ \operatorname{res} = (G : U)$ on $H^n$ (Corollary (1.5.7)), for $n \ge 1$
- [Corestriction after restriction on Tate cohomology](change-of-group/corestriction-after-restriction-on-tate-cohomology.md),
  for the same formula on $\hat H^n$ for finite $G$ and every $n \in \mathbb{Z}$
- [Cohomology of a finite group with discrete coefficients](cohomology-of-a-finite-group-with-discrete-coefficients.md),
  for the identification of $H^n$ of a finite group with Tate cohomology for $n \ge 1$
- [Cohomology as a direct limit over finite quotients](cohomology-as-a-direct-limit-over-finite-quotients.md),
  for the torsion of $H^n(G, A)$ from that of the finite levels

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §6, Proposition (1.6.1) and the
  conclusion after it, p. 60, where $\hat H^n(G, A) = H^n(G, A)$ for $n \ge 1$ and profinite $G$:

  > (1.6.1) Proposition. Let $G$ be a profinite group and let $U$ be an open subgroup. Assume that $G$ is finite or
  > that $n \ge 1$. Then for every discrete $G$-module $A$ such that $\hat H^n(U, A) = 0$, we have
  > $(G : U)\hat H^n(G, A) = 0$. In particular, if $G$ is finite, then $\hat H^n(G, A)$ is annihilated by the order
  > of $G$. If, moreover, $A$ is finitely generated as a $\mathbb{Z}$-module, then $\hat H^n(G, A)$ is finite.
  >
  > We conclude that for arbitrary profinite groups $G$ the cohomology groups $H^n(G, A)$, $n \ge 1$, are torsion
  > groups, since by (1.2.5) $H^n(G, A) = \varinjlim_U H^n(G/U, A^U)$, where $U$ runs through the open normal
  > subgroups of $G$.

- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Propositions 1.7.4 and 1.8.23 and Corollary 1.7.5, for finite $G$.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Corollary 4.3, p. 88, for the torsion of $H^n(G, A)$, $n > 0$.
