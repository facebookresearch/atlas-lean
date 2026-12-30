# Dualizing modules and the abstract duality theorems

This node is still to be broken down. It covers dualizing modules, trace maps and the abstract duality theorems for
profinite groups of finite [cohomological dimension](cohomological-dimension.md), and duality relative to a class
formation, from which local and global Tate duality are derived. For a profinite group $G$ and a discrete
$G$-module $A$, let $D_i(A) = \varinjlim_U H^i(U, A)^*$, over the open normal subgroups $U$ and the duals of the
corestrictions, where $X^*$ is the Pontryagin dual of a discrete torsion group $X$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- for finite strict cohomological dimension, the dualizing module and the duality theorem: if
  $n = \operatorname{scd} G < \infty$, the canonical map $H^n(G, A)^* \to \operatorname{Hom}_G(A, D_n(\mathbb{Z}))$ is an
  isomorphism for every discrete module $A$, and $D = D_n(\mathbb{Z})$ is the dualizing module of $G$, which is also
  that of every open subgroup (Theorem (3.4.1) and the remark after it); Corollary (3.4.2); and the duality theorem
  (3.4.3): if moreover $D_k(\mathbb{Z}) = 0$ for $k < n$, then for $A$ finitely generated over $\mathbb{Z}$ whose
  $\ell$-primary part is nontrivial only for primes $\ell$ such that $D$ is $\ell$-divisible, cup product and the
  trace map $\operatorname{tr} \colon H^n(G, D) \to \mathbb{Q}/\mathbb{Z}$ give
  $H^i(G, \operatorname{Hom}(A, D)) \cong H^{n-i}(G, A)^*$ for all $i$, with Remark 1 after (3.4.3) on replacing the
  trace by any isomorphism $H^n(G, D) \cong \mathbb{Q}/\mathbb{Z}$;
- for a nonempty set $P$ of primes with $\operatorname{cd}_P G = n < \infty$, the dualizing module $D_P = D_n(\mathbb{Z}_P)$
  of the $P$-torsion modules, which is also that of every open subgroup (Theorem (3.4.4) and the remark after
  (3.4.1)); Serre's criterion relating $\operatorname{scd}_p G$ to $D_{(p)}$ (Corollary (3.4.5)); and the duality
  theorem for finite modules (3.4.6): $D_i(\mathbb{Z}/p\mathbb{Z}) = 0$ for $p \in P$ and $i < n$ if and only if cup
  product and the trace give $H^i(G, \operatorname{Hom}(A, D_P)) \cong H^{n-i}(G, A)^*$ for all $i$ and all finite
  $P$-torsion modules $A$;
- duality relative to a class formation: the Tate–Nakayama theorem (Milne, *Arithmetic Duality Theorems*,
  Theorem I.0.2), the reciprocity map of a class formation (Theorem I.1.3) and the duality theorem for a class
  formation (Theorem I.1.8); and the duality theorem for a level-compact formation module $C$ with divisible
  universal norm groups $N_U C$ (Neukirch–Schmidt–Wingberg (3.1.11)), stated with the
  [Tate cohomology of profinite groups](discrete-coefficients/tate-cohomology-of-profinite-groups.md) and
  [level-compact modules](discrete-coefficients/level-compact-modules.md).

## Depends on

- [Cohomology of a profinite group with discrete coefficients](discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Cohomological dimension of a profinite group](cohomological-dimension.md)
- [Strict cohomological dimension](strict-cohomological-dimension.md)
- [Cohomological $p$-dimension](cohomological-pdimension.md)
- [Strict cohomological $p$-dimension](strict-cohomological-pdimension.md)
- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [Corestriction for open subgroups](discrete-coefficients/change-of-group/corestriction.md)
- [The action of the quotient on the cohomology of a normal subgroup](discrete-coefficients/change-of-group/action-of-the-quotient-on-the-cohomology-of-a-normal-subgroup.md)
- [Cup products for profinite groups](discrete-coefficients/cup-products.md)
- [Subgroup invariants](subgroup-invariants.md)
- [Tate cohomology groups of a finite group](../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md)
- [Cup products in Tate cohomology](../../cup-products/cup-products-in-tate-cohomology.md)
- [Tate cohomology of profinite groups](discrete-coefficients/tate-cohomology-of-profinite-groups.md)
- [Level-compact modules](discrete-coefficients/level-compact-modules.md)
- [Level-compact structure](level-compact-structure.md)

## Proof depends on

- [Transitivity of inflation, restriction and corestriction](discrete-coefficients/change-of-group/transitivity-of-inflation-restriction-and-corestriction.md)
- [Conjugation commutes with inflation, restriction and corestriction](discrete-coefficients/change-of-group/conjugation-commutes-with-inflation-restriction-and-corestriction.md)
- [Positive-degree continuous cohomology of a profinite group with discrete coefficients is torsion](exists-nsmul-eq-zero-of-discrete-topolog.md)
- [Cohomology commutes with direct limits](discrete-coefficients/cohomology-commutes-with-direct-limits.md)
- [The long exact cohomology sequence](discrete-coefficients/long-exact-cohomology-sequence.md)
- [Functoriality and the connecting homomorphisms](discrete-coefficients/change-of-group/functoriality-and-connecting-homomorphisms.md)
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../restriction-corestriction-inflation-and-tate-s-theorem.md)
- [Shapiro's lemma for profinite groups](discrete-coefficients/shapiro-s-lemma.md), used in the proofs of (3.4.1)
  and (3.4.6)
- [Properties of cohomological dimension](properties-of-cohomological-dimension.md), for (3.3.4) and (3.3.5) in
  these proofs; the proof of (3.4.1) also uses Proposition (3.3.11), as Neukirch–Schmidt–Wingberg cite it there,
  which an expansion of this node states
- [The long exact Tate cohomology sequence of level-compact modules](discrete-coefficients/long-exact-tate-cohomology-sequence-of-level-compact-modules.md)
- [Pontryagin duality and the self-duality of local fields](../../../../Analysis/harmonic-analysis/pontryagin-duality-and-self-duality-of-local-fields.md)

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter III, §4, the modules $D_i(A)$ and
  Theorem (3.4.1) with the remark after it, pp. 181–182; Corollary (3.4.2) and Duality Theorem (3.4.3),
  p. 183, with Remark 1 after it, p. 184; Theorem (3.4.4) and Corollary (3.4.5), p. 185; Duality Theorem (3.4.6),
  p. 186; Chapter III, §1, Duality Theorem (3.1.11), p. 160. The definitions and statements:

  > $D_i(A) = \varinjlim_U H^i(U, A)^*$, where $U$ runs through the open normal subgroups of $G$ and the limit is
  > taken over the maps $\operatorname{cor}^*$ dual to the corestriction. (p. 181)
  >
  > (3.4.1) Theorem. If $n = \operatorname{scd} G < \infty$, then the map
  > $\varphi_A \colon H^n(G, A)^* \longrightarrow \operatorname{Hom}_G(A, D_n(\mathbb{Z}))$ is an isomorphism for all
  > $A \in \mathrm{Mod}(G)$. We call the $G$-module $D = D_n(\mathbb{Z})$ the dualizing module of $G$.
  >
  > Remark: By definition, the dualizing module of an open subgroup $U$ of $G$ is the dualizing module of $G$
  > regarded as a $U$-module. (p. 182)
  >
  > (3.4.2) Corollary. For $A \in \mathrm{Mod}(G)$, we have a functorial homomorphism
  > $D_i(A) \longrightarrow \operatorname{Hom}(A, D_i(\mathbb{Z}))$, which is an isomorphism for $i = \operatorname{scd} G$
  > if $A$ is a finitely generated $\mathbb{Z}$-module. (p. 183)
  >
  > (3.4.3) Duality Theorem. Let $G$ be a profinite group of strict cohomological dimension
  > $\operatorname{scd} G = n < \infty$ such that $D_k(\mathbb{Z}) = 0$ for $k < n$. Let $A \in \mathrm{Mod}(G)$ be
  > finitely generated over $\mathbb{Z}$ and assume that the $\ell$-primary part of $A$ is nontrivial only for prime
  > numbers $\ell$ such that $D = D_n(\mathbb{Z})$ is $\ell$-divisible. Then for all $i \in \mathbb{Z}$ the
  > cup-product and the trace map
  > $H^i(G, \operatorname{Hom}(A, D)) \times H^{n-i}(G, A) \xrightarrow{\cup} H^n(G, D) \xrightarrow{\operatorname{tr}} \mathbb{Q}/\mathbb{Z}$
  > yield an isomorphism $H^i(G, \operatorname{Hom}(A, D)) \cong H^{n-i}(G, A)^*$. (p. 183)
  >
  > Remarks: 1. Setting $i = n$ and $A = \mathbb{Z}$, we see that the trace map
  > $\operatorname{tr} \colon H^n(G, D) \to \mathbb{Q}/\mathbb{Z}$ is an isomorphism. It is clear that the duality
  > theorem remains valid if we replace it by any other isomorphism $H^n(G, D) \cong \mathbb{Q}/\mathbb{Z}$. (p. 184)
  >
  > (3.4.4) Theorem. If $\operatorname{cd}_P G = n < \infty$, then for all $A \in \mathrm{Mod}_P(G)$, the map
  > $\varphi_A \colon H^n(G, A)^* \longrightarrow \operatorname{Hom}_G(A, D_n(\mathbb{Z}_P))$ is an isomorphism, and, if
  > $A$ is finite, we obtain an isomorphism of $G$-modules $D_n(A) \cong \operatorname{Hom}(A, D_n(\mathbb{Z}_P))$.
  > (p. 185)
  >
  > (3.4.5) Corollary (Serre Criterion). Let $p$ be a prime number and let $1 \le n = \operatorname{cd}_p G < \infty$.
  > We have $\operatorname{scd}_p G = n + 1$ if and only if there exists an open subgroup $U$ of $G$ such that
  > $D_{(p)}^U$ contains a subgroup isomorphic to $\mathbb{Q}_p/\mathbb{Z}_p$. (p. 185)
  >
  > (3.4.6) Duality Theorem. For a profinite group with $\operatorname{cd}_P G = n < \infty$, the following assertions
  > are equivalent. (i) $D_i(\mathbb{Z}/p\mathbb{Z}) = 0$ for all $p \in P$ and all $i < n$. (ii) For all
  > $i \in \mathbb{Z}$ and all finite $G$-modules $A \in \mathrm{Mod}_P(G)$, the cup-product and the trace map
  > $H^i(G, \operatorname{Hom}(A, D_P)) \times H^{n-i}(G, A) \xrightarrow{\cup} H^n(G, D_P) \xrightarrow{\operatorname{tr}} \mathbb{Q}_P/\mathbb{Z}_P$
  > yield an isomorphism $H^i(G, \operatorname{Hom}(A, D_P)) \cong H^{n-i}(G, A)^*$. (p. 186)
  >
  > (3.1.11) Duality Theorem. Let $G$ be a profinite group and let $C$ be a level-compact formation module for $G$
  > such that the group of universal norms $N_U C$ is divisible for all open subgroups $U$ of $G$. Let $A$ be a
  > discrete $G$-module which is finitely generated as a $\mathbb{Z}$-module. (p. 160)
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0, Theorem 0.2 (Tate–Nakayama), and §1, Theorems 1.3 and 1.8.
