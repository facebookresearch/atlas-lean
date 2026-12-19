/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shared notions for formations of finite groups

Local (saturated) formations and residuals, on top of `FiniteGroupClass`, `IsFormation` and the
inclusion of classes `ClassLE` from the MathlibExt module on Kourovka Notebook Problem 13.51. Shared
by WantedExt entries for Kourovka Notebook Problems 9.58, 9.60 and 9.73 so that they speak about the
same notions. The residual and saturation predicates of the 12.97 and 11.91 entries are stated for
other carriers (the `GroupClass` structure of 12.97, and isomorphism-closed classes of finite
soluble groups in 11.91), so they do not apply to `FiniteGroupClass`.
-/

module

public import MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteGroupFormationShared

open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted

/-- **Local formation of finite groups.** A class $\mathfrak{F}$ of finite groups is a local
formation when it is a formation, contains the trivial group, and is saturated: a finite group $G$
belongs to $\mathfrak{F}$ whenever $G/\Phi(G)$ does, where $\Phi(G)$ is the Frattini subgroup of
$G$.

Remark, not stated by this definition: by the Gaschütz–Lubeseder–Schmid theorem, a nonempty
formation of finite groups is local, that is, defined by a formation function (a local
satellite), if and only if it is saturated.

Source: L. A. Shemetkov, "Local definitions of formations of finite groups", arXiv:1103.6259 (the
version read), Section 3, Theorem 3.2, which cites K. Doerk and T. Hawkes, *Finite Soluble
Groups*, de Gruyter, 1992, Theorem IV.4.6 (not read here). -/
def IsLocalFormation (𝔉 : FiniteGroupClass) : Prop :=
  IsFormation 𝔉 ∧ 𝔉 Unit ∧ ∀ (G : Type) [Group G] [Finite G], 𝔉 (G ⧸ frattini G) → 𝔉 G

/-- **Residual of a finite group with respect to a class.** For a class $\mathfrak{F}$ of finite
groups and a finite group $G$, the $\mathfrak{F}$-residual $G^{\mathfrak{F}}$ is the intersection
of all normal subgroups $N$ of $G$ with $G/N \in \mathfrak{F}$.

Remark, not stated by this definition: when $\mathfrak{F}$ is a formation containing the trivial
group, $G/G^{\mathfrak{F}} \in \mathfrak{F}$, so $G^{\mathfrak{F}}$ is the smallest such $N$.

Source: L. A. Shemetkov, "Local definitions of formations of finite groups", arXiv:1103.6259 (the
version read), Section 2, where, following Gaschütz, the $\mathfrak{F}$-residual is the least
normal subgroup with quotient in $\mathfrak{F}$. -/
def residual (𝔉 : FiniteGroupClass) (G : Type) [Group G] [Finite G] : Subgroup G :=
  ⨅ (N : Subgroup G) (_ : N.Normal) (_ : 𝔉 (G ⧸ N)), N

end MathlibExt.GroupTheory.FiniteGroupFormationShared
