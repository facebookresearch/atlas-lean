# Simple modules over pro-p-groups

Let $p$ be a prime number and $G$ a pro-$p$-group, a profinite group whose finite quotients by open normal subgroups
are $p$-groups. Every discrete simple $p$-primary $G$-module $A$ (a nonzero discrete $G$-module whose elements have
$p$-power order and whose only submodules are $0$ and $A$) is isomorphic to $\mathbb{Z}/p\mathbb{Z}$ with the trivial
action of $G$. In particular, a $p$-primary discrete $G$-module $A$ is zero if and only if $A^G = 0$.

Consequently, every finite $p$-primary $G$-module, for instance a finite module killed by $p$ over a finite
$p$-group, has a composition series whose factors are all isomorphic to $\mathbb{Z}/p\mathbb{Z}$ with the trivial
action, since the factors of a composition series are simple.

## Depends on

- [Continuous Module](../../../../lie-and-topological-representations/discrete-gmodules/continuous-module.md), for the discrete
  $G$-modules

## Proof depends on

- [Modules over a finite p-group with no invariants](../../../../../GroupTheory/finite-p-groups/pprimary-modules-finite-pgroup/eq-zero-of-invariants-or-coinvariants.md), applied to the
  finite $p$-group $G/U$ acting on $A^U \ne 0$ for a suitable open normal subgroup $U$, which gives $A^G \ne 0$

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §6, the remarks on simple modules
  before Corollary (1.6.13), pp. 70–71, and Corollary (1.6.13) with its proof, p. 71:

  > Recall that a $G$-module $A \ne 0$ is said to be simple if it does not contain any submodule other than $0$ and
  > $A$ itself. … We conclude that a simple module is finite and there exists a unique prime number $p$ such that
  > $pA = 0$.
  >
  > (1.6.13) Corollary. Let $G$ be a pro-$p$-group. Then every discrete simple $p$-primary $G$-module $A$ is
  > isomorphic to $\mathbb{Z}/p\mathbb{Z}$ (with trivial $G$-action). In particular, if $A$ is a $p$-primary
  > $G$-module, then $A = 0$ if and only if $A^G = 0$.

  The composition series in the second paragraph follows, its factors being simple.
