/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.NormalProducts
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.NormalSubgroups
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftNormalProducts

/-!
# A Fitting class of supersoluble groups with a noncentral minimal normal subgroup

The witness is a semidirect product of an explicit group of order `11 ^ 5` by a group of order
five. The action on the order-eleven center of the derived subgroup makes that center minimal
normal but not central. The class is constructed independently of the property being refuted:
its members have an eleven-by-five series and a prescribed key section after dividing out the
five-core. The two closure proofs treat normal subgroups and overlapping normal products.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.91 (H.
Heineken). UnsolvedMath record UM-00700908 (`KOU-12.91`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

## References

[H. Heineken, *More metanilpotent Fitting classes with bounded chief factor ranks*
(pp. 241–251)][heineken1997metanilpotent] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FittingSupersolubleCentralKourovka12Problem91Wanted

/-- **Isomorphism-closed classes of groups (Kourovka 12.91).** A class of groups is a property of
groups (in the lowest type universe) that is closed under isomorphism: whenever a group $H$ has the
property and $H$ is isomorphic to a group $K$, then $K$ has the property. Only the finite members of
a class are used in Kourovka Problem 12.91. -/
structure GroupClass where
  /-- Membership predicate. -/
  mem : ∀ (H : Type) [Group H], Prop
  /-- Closure under isomorphism. -/
  iso : ∀ (H K : Type) [Group H] [Group K], (H ≃* K) → mem H → mem K

/-- **Fitting classes (Kourovka 12.91).** A class $\mathfrak{X}$ of groups is a Fitting class (of
finite groups) if, for every finite group $G$: whenever $G \in \mathfrak{X}$, every normal subgroup
of $G$ belongs to $\mathfrak{X}$; and whenever $N_1$ and $N_2$ are normal subgroups of $G$ that
belong to $\mathfrak{X}$, the subgroup $N_1 N_2$ they generate belongs to $\mathfrak{X}$. -/
def IsFitting (X : GroupClass) : Prop :=
  (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N.Normal → X.mem G → X.mem N) ∧
  ∀ (G : Type) [Group G] [Finite G] (N₁ N₂ : Subgroup G), N₁.Normal → N₂.Normal →
    X.mem N₁ → X.mem N₂ → X.mem ↥(N₁ ⊔ N₂)

/-- **Supersoluble groups (Kourovka 12.91).** A group $G$ is supersoluble if it has a chain of
subgroups $1 = G_0 \le G_1 \le \cdots \le G_k = G$, each normal in $G$, such that for every $i < k$
there is an element $x \in G_{i+1}$ with $G_{i+1} = \langle x \rangle G_i$; that is, every factor
$G_{i+1}/G_i$ is cyclic. -/
def IsSupersoluble (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (s : ℕ → Subgroup G), s 0 = ⊥ ∧ s k = ⊤ ∧ ∀ i < k, s i ≤ s (i + 1) ∧
    (s i).Normal ∧ ∃ x ∈ s (i + 1), s (i + 1) = Subgroup.closure {x} ⊔ s i

/-- **Minimal normal subgroups (Kourovka 12.91).** A subgroup $N$ of a group $G$ is minimal normal
if $N$ is a nontrivial normal subgroup of $G$ and every nontrivial normal subgroup $M$ of $G$ with
$M \le N$ equals $N$. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → M ≤ N → M = N

/-- **Heineken's question on Fitting classes of supersoluble groups.** The proposition that for
every class $\mathfrak{X}$ of groups that is a Fitting class and all of whose finite members are
supersoluble, every minimal normal subgroup of every finite group $G \in \mathfrak{X}$ is contained
in the center of $G$.

This is Kourovka Problem 12.91 (H. Heineken). -/
def fittingSupersolubleMinimalNormalCentral : Prop :=
  ∀ X : GroupClass, IsFitting X →
    (∀ (G : Type) [Group G] [Finite G], X.mem G → IsSupersoluble G) →
    ∀ (G : Type) [Group G] [Finite G], X.mem G →
      ∀ N : Subgroup G, IsMinimalNormal N → N ≤ Subgroup.center G

open HeinekenWitness HeinekenWitness.Key

/-- The class obtained by lifting the key section through the five-core and eleven-residual. -/
def heinekenClass : GroupClass where
  mem G _ := Model G
  iso _ _ _ _ e := model_iso e

private theorem fitting_of_key (one : KeyOne) (two : KeyTwo) : IsFitting heinekenClass := by
  refine ⟨fun _ _ _ N _ h => normal_model one N h, ?_⟩
  intro G _ _ A B hnA hnB ha hb
  exact model_normal_product two (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B))
    (codisjoint_iff.mp (Subgroup.codisjoint_subgroupOf_sup A B))
    (model_iso (Subgroup.subgroupOfEquivOfLe (show A ≤ A ⊔ B from le_sup_left)).symm ha)
    (model_iso (Subgroup.subgroupOfEquivOfLe (show B ≤ A ⊔ B from le_sup_right)).symm hb)

/-- The lifted class is closed under normal subgroups and normal products. -/
theorem heinekenClass_isFitting : IsFitting heinekenClass :=
  fitting_of_key HeinekenWitness.Select.key_one HeinekenWitness.Copies.key_two

/-- Every member of the lifted class has a normal series with cyclic factors. -/
theorem heinekenClass_supersoluble {G : Type} [Group G] (hG : heinekenClass.mem G) :
    IsSupersoluble G :=
  model_series hG

/-- **A Fitting class of supersoluble groups with a non-central minimal normal subgroup.** There
exist a class $\mathfrak{X}$ of groups that is a Fitting class and all of whose finite members are
supersoluble, a finite group $G \in \mathfrak{X}$, and a minimal normal subgroup $N$ of $G$ that is
not contained in the center of $G$.

This answers Kourovka Problem 12.91 in the negative.

Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.91 (H. Heineken);
resolution: H. Heineken, Rend. Sem. Mat. Univ. Padova 98 (1997), 241-251, Kourovka Archive, Problem
12.91: No, it does not.
-/
public theorem fittingSupersolubleMinimalNormalCentral_refuted :
    ¬ fittingSupersolubleMinimalNormalCentral := by
  intro h
  exact N_noncentral (h heinekenClass heinekenClass_isFitting
    (fun _ _ _ => heinekenClass_supersoluble) H (model_of_member member_H) N N_minimal)

end MathlibExt.GroupTheory.FittingSupersolubleCentralKourovka12Problem91Wanted
