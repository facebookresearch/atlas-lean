# Induced modules are cohomologically trivial

This node is still to be broken down. Let $G$ be a profinite group and $A$ a discrete $G$-module. A discrete
$G$-module $M$ is cohomologically trivial if $H^n(H, M) = 0$ for all closed subgroups $H$ of $G$ and all $n > 0$.
The node states that the induced module $\operatorname{Ind}_G(A)$ is cohomologically trivial, and more generally
that so is every induced $G$-module, such as the modules $X^n(G, A) = \operatorname{Map}(G^{n+1}, A)$ of the standard
resolution, which are induced as $H$-modules for every closed subgroup $H$.

## Expansion

For each closed subgroup $H$ of $G$, the remaining results are:

- A homeomorphism $G \cong H \times G/H$ compatible with right multiplication by $H$ on $G$ and on
  the first factor, with trivial action on the space $G/H$ of left cosets.
- For an induced $G$-module $M$, the restriction to $H$ is induced over $H$, and if $H$ is normal,
  the fixed subgroup $M^H$ is induced over $G/H$ (Proposition (1.3.6)(ii)).

## Depends on

- [Induced modules are acyclic](induced-modules-are-acyclic.md), for the continuous function module
  $\operatorname{Ind}_G(A)$ and its $G$-action
- [Cohomology of a profinite group with discrete coefficients](cohomology-with-discrete-coefficients.md), for
  $H^n(H,M)$ and the standard resolution terms $X^n(G,A)$ with their diagonal action
- [Restriction of discrete abelian actions](../../discrete-topological-representations-from-group/res.md),
  for the restricted $H$-module structure on $M$

## Proof depends on

- [Subgroup invariants](../subgroup-invariants.md), for the fixed subgroup $M^H$
- [Continuous coinduction from the trivial group](../../coinduction-from-the-trivial-group.md), for the
  equivalence between right translation and the action on $\operatorname{Ind}_G(A)$
- [Exponential law for the ordinary compact-open topology](../../../../../Topology/not-yet-classified/exponential-law/curry-of-t2-space.md),
  for the homeomorphism $C(H \times G/H,A) \cong C(H,C(G/H,A))$ of continuous mapping spaces
- [Compact-open maps into a discrete space](../../../../../Topology/function-spaces/discrete-topology-of-compact-domain.md),
  for the discreteness of $C(G/H,A)$ and $C(G^n,A)$
- [Topology of iterated coinduction](../../continuous-coind-smul.md), for joint continuity of the action
  on $C(G,V)$ when the action on the coefficient module $V$ is jointly continuous
- [Cohomology commutes with direct limits](cohomology-commutes-with-direct-limits.md), for functoriality
  of cohomology in the coefficients
- [Induced modules are acyclic](induced-modules-are-acyclic.md), for vanishing in positive degrees over $H$
  with coefficients in an induced $H$-module

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §3, Definition (1.3.5) and
  Proposition (1.3.6), p. 31, and Proposition (1.3.7) with its proof, p. 32; Chapter I, §1, Exercise 4 is cited
  as Neukirch–Schmidt–Wingberg cite it in the proof of (1.3.6), not read here. The statements, pp. 31–32:

  > (1.3.6) Proposition. … (ii) An induced $G$-module $A$ is also an induced $H$-module for every closed subgroup
  > $H$ of $G$, and if $H$ is normal, then $A^H$ is an induced $G/H$-module.
  >
  > (1.3.7) Proposition. The induced $G$-modules $M = \operatorname{Ind}_G(A)$ are cohomologically trivial. If $G$ is
  > finite, we have moreover $\hat H^n(G, M) = 0$ for all $n \in \mathbb{Z}$.
  >
  > (from the proof of (1.3.7)) If $H$ is a closed subgroup of $G$, then by (1.3.6) we may write
  > $\operatorname{Ind}_G(A) = \operatorname{Ind}_H(B)$ and get $H^n(H, \operatorname{Ind}_G(A)) = 0$.
