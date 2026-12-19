/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AndersonSingleLinkageGAC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Anderson (2011) Single-Linkage-Class Global Attractor Conjecture

We instantiate the theorems of `Domains.Biology.Dynamics.AndersonSingleLinkageGAC` on four
concrete single-linkage-class complex-balanced networks:

1. Reversible pair `A ⇌ B` (2 species, 2 reactions, unit rates),
2. Cyclic 3-complex reaction `A → B → C → A` (irreversible yet weakly reversible and complex
   balanced),
3. Nonlinear dimerization `2A ⇌ B` with rate constants `(1, 4)` and equilibrium `(2, 1)`,
4. Autocatalytic network `A + B ⇌ 2A`, which possesses a boundary equilibrium `(0, 2)` inside the
   stoichiometric compatibility class of `(1, 1)`, demonstrating nontrivial boundary repulsion.

We also guard `#print axioms` on every main theorem in
`Domains.Biology.Dynamics.AndersonSingleLinkageGAC`.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Domains.Biology.Dynamics.AndersonSingleLinkageGAC
open Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.AndersonSingleLinkageGAC

/-! ### Example 1: Reversible pair `A ⇌ B` -/

/-- The reversible pair `A ⇌ B` (`0 = A`, `1 = B`). -/
def reversiblePair : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![1, 0], ![0, 1]]
  prod := ![![0, 1], ![1, 0]]

theorem reversiblePair_complexBalanced :
    reversiblePair.IsComplexBalanced (fun _ => 1) ![1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  simp [ReactionNetwork.rate, reversiblePair, add_comm]

theorem reversiblePair_hasSingleLinkageClass : HasSingleLinkageClass reversiblePair := by
  have hne : Nonempty reversiblePair.complexes := ⟨⟨_, src_mem_complexes 0⟩⟩
  refine ⟨fun c₁ c₂ => ?_⟩
  have hreach (c : reversiblePair.complexes) :
      reversiblePair.linkageGraph.Reachable c ⟨_, src_mem_complexes 0⟩ := by
    obtain ⟨y, hy⟩ := c
    obtain ⟨r, hr | hr⟩ := mem_complexes.mp hy <;> fin_cases r
    · have hEq : (⟨y, hy⟩ : reversiblePair.complexes) = ⟨_, src_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
    · have hEq : (⟨y, hy⟩ : reversiblePair.complexes) = ⟨_, prod_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
      exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : reversiblePair.complexes) = ⟨_, prod_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
      exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : reversiblePair.complexes) = ⟨_, src_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
  exact (hreach c₁).trans (hreach c₂).symm

theorem reversiblePair_numLinkageClasses : reversiblePair.numLinkageClasses = 1 :=
  (hasSingleLinkageClass_iff_numLinkageClasses_eq_one reversiblePair).mp
    reversiblePair_hasSingleLinkageClass

theorem reversiblePair_equilibrium_two :
    reversiblePair.massActionField (fun _ => 1) ![2, 2] = 0 := by
  ext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, reversiblePair, Fin.sum_univ_two, Fin.prod_univ_two]

theorem reversiblePair_class_31 :
    (![2, 2] : Fin 2 → ℝ) - ![3, 1] ∈ reversiblePair.stoichiometricSubspace := by
  have hmem : (fun s => (reversiblePair.prod 0 s : ℝ) - reversiblePair.src 0 s) ∈
      reversiblePair.stoichiometricSubspace := Submodule.subset_span ⟨0, rfl⟩
  convert hmem using 1
  ext s
  fin_cases s <;> norm_num [reversiblePair]

/-- Global forward existence, persistence, and global attraction to `(2, 2)` for `A ⇌ B`
starting at `(3, 1)`. -/
theorem reversiblePair_global_attractor_31 :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![3, 1] ∧
      (∀ t, 0 ≤ t → ∀ s, 0 < x t s) ∧
      (∀ t, 0 ≤ t → HasDerivAt x (reversiblePair.massActionField (fun _ => 1) (x t)) t) ∧
      (∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s) ∧
      Tendsto x atTop (𝓝 ![2, 2]) := by
  have hk : ∀ r : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) r := by simp
  have hc : ∀ s : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hx0 : ∀ s : Fin 2, (0 : ℝ) < (![3, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hceq : ∀ s : Fin 2, (0 : ℝ) < (![2, 2] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  obtain ⟨x, hx0eq, hpos, hderiv⟩ := exists_global_solution_of_isComplexBalanced reversiblePair
    hk hc reversiblePair_complexBalanced hx0
  have hpers := persistent_of_hasSingleLinkageClass reversiblePair
    reversiblePair_hasSingleLinkageClass hk hc reversiblePair_complexBalanced hderiv
    (hx0eq ▸ hx0)
  have htend := tendsto_equilibrium_of_hasSingleLinkageClass reversiblePair
    reversiblePair_hasSingleLinkageClass hk hc reversiblePair_complexBalanced hderiv
    (hx0eq ▸ hx0) hceq (hx0eq ▸ reversiblePair_class_31) reversiblePair_equilibrium_two
  exact ⟨x, hx0eq, hpos, hderiv, hpers, htend⟩

/-! ### Example 2: Irreversible cyclic 3-complex reaction `A → B → C → A` -/

/-- The cyclic network `A → B → C → A` (`0 = A`, `1 = B`, `2 = C`). -/
def cyclicThree : ReactionNetwork (Fin 3) (Fin 3) where
  src := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  prod := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

theorem cyclicThree_complexBalanced :
    cyclicThree.IsComplexBalanced (fun _ => 1) ![1, 1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_three]
  simp only [ReactionNetwork.rate, cyclicThree, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.prod_univ_three, one_pow, mul_one]
  ring

theorem cyclicThree_hasSingleLinkageClass : HasSingleLinkageClass cyclicThree := by
  have hne : Nonempty cyclicThree.complexes := ⟨⟨_, src_mem_complexes 0⟩⟩
  refine ⟨fun c₁ c₂ => ?_⟩
  have h01 : cyclicThree.linkageGraph.Reachable ⟨_, src_mem_complexes 0⟩
      ⟨_, src_mem_complexes 1⟩ := by
    have hEq : (⟨cyclicThree.prod 0, prod_mem_complexes 0⟩ : cyclicThree.complexes) =
        ⟨cyclicThree.src 1, src_mem_complexes 1⟩ := by
      ext s; fin_cases s <;> rfl
    rw [← hEq]
    exact src_reachable_prod 0
  have h12 : cyclicThree.linkageGraph.Reachable ⟨_, src_mem_complexes 1⟩
      ⟨_, src_mem_complexes 2⟩ := by
    have hEq : (⟨cyclicThree.prod 1, prod_mem_complexes 1⟩ : cyclicThree.complexes) =
        ⟨cyclicThree.src 2, src_mem_complexes 2⟩ := by
      ext s; fin_cases s <;> rfl
    rw [← hEq]
    exact src_reachable_prod 1
  have hreach (c : cyclicThree.complexes) :
      cyclicThree.linkageGraph.Reachable c ⟨_, src_mem_complexes 0⟩ := by
    obtain ⟨y, hy⟩ := c
    obtain ⟨r, hr | hr⟩ := mem_complexes.mp hy <;> fin_cases r
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 1⟩ :=
        Subtype.ext hr.symm
      rw [hEq]; exact h01.symm
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 2⟩ :=
        Subtype.ext hr.symm
      rw [hEq]; exact (h01.trans h12).symm
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 1⟩ :=
        Subtype.ext hr.symm
      rw [hEq]; exact h01.symm
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 2⟩ :=
        Subtype.ext hr.symm
      rw [hEq]; exact (h01.trans h12).symm
    · have hEq : (⟨y, hy⟩ : cyclicThree.complexes) = ⟨_, src_mem_complexes 0⟩ :=
        Subtype.ext hr.symm
      rw [hEq]
  exact (hreach c₁).trans (hreach c₂).symm

theorem cyclicThree_weaklyReversible : cyclicThree.IsWeaklyReversible :=
  isWeaklyReversible_of_isComplexBalanced cyclicThree (by simp)
    (by intro s; fin_cases s <;> norm_num) cyclicThree_complexBalanced

theorem cyclicThree_equilibrium_two :
    cyclicThree.massActionField (fun _ => 1) ![2, 2, 2] = 0 := by
  ext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, cyclicThree, Fin.sum_univ_three, Fin.prod_univ_three]

theorem cyclicThree_class_411 :
    (![2, 2, 2] : Fin 3 → ℝ) - ![4, 1, 1] ∈ cyclicThree.stoichiometricSubspace := by
  have h0 : (fun s => (cyclicThree.prod 0 s : ℝ) - cyclicThree.src 0 s) ∈
      cyclicThree.stoichiometricSubspace := Submodule.subset_span ⟨0, rfl⟩
  have h1 : (fun s => (cyclicThree.prod 1 s : ℝ) - cyclicThree.src 1 s) ∈
      cyclicThree.stoichiometricSubspace := Submodule.subset_span ⟨1, rfl⟩
  have hcomb := cyclicThree.stoichiometricSubspace.add_mem
    (cyclicThree.stoichiometricSubspace.smul_mem (2 : ℝ) h0) h1
  convert hcomb using 1
  ext s
  fin_cases s <;> norm_num [cyclicThree]

/-- Every positive forward trajectory of `A → B → C → A` starting at `(4, 1, 1)` converges
to `(2, 2, 2)`. -/
theorem cyclicThree_tendsto_222 {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 = ![4, 1, 1])
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (cyclicThree.massActionField (fun _ => 1) (x t)) t) :
    Tendsto x atTop (𝓝 ![2, 2, 2]) :=
  tendsto_equilibrium_of_hasSingleLinkageClass cyclicThree cyclicThree_hasSingleLinkageClass
    (by simp) (by intro s; fin_cases s <;> norm_num) cyclicThree_complexBalanced hx
    (hx0 ▸ fun s => by fin_cases s <;> norm_num)
    (by intro s; fin_cases s <;> norm_num) (hx0 ▸ cyclicThree_class_411)
    cyclicThree_equilibrium_two

/-! ### Example 3: Nonlinear dimerization `2A ⇌ B` -/

/-- Dimerization `2A ⇌ B` (`0 = A`, `1 = B`). -/
def dimer : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![2, 0], ![0, 1]]
  prod := ![![0, 1], ![2, 0]]

noncomputable def kDimer : Fin 2 → ℝ := ![1, 4]
noncomputable def cDimer : Fin 2 → ℝ := ![2, 1]

theorem kDimer_pos : ∀ r, 0 < kDimer r := by
  intro r; fin_cases r <;> norm_num [kDimer]

theorem cDimer_pos : ∀ s, 0 < cDimer s := by
  intro s; fin_cases s <;> norm_num [cDimer]

theorem dimer_complexBalanced : dimer.IsComplexBalanced kDimer cDimer := by
  classical
  have hrate (r : Fin 2) : dimer.rate kDimer cDimer r = 4 := by
    fin_cases r <;> norm_num [ReactionNetwork.rate, dimer, kDimer, cDimer, Fin.prod_univ_two]
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_two, hrate]
  simp only [dimer, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact add_comm _ _

theorem dimer_hasSingleLinkageClass : HasSingleLinkageClass dimer := by
  have hne : Nonempty dimer.complexes := ⟨⟨_, src_mem_complexes 0⟩⟩
  refine ⟨fun c₁ c₂ => ?_⟩
  have hreach (c : dimer.complexes) :
      dimer.linkageGraph.Reachable c ⟨_, src_mem_complexes 0⟩ := by
    obtain ⟨y, hy⟩ := c
    obtain ⟨r, hr | hr⟩ := mem_complexes.mp hy <;> fin_cases r
    · have hEq : (⟨y, hy⟩ : dimer.complexes) = ⟨_, src_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]
    · have hEq : (⟨y, hy⟩ : dimer.complexes) = ⟨_, prod_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]; exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : dimer.complexes) = ⟨_, prod_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]; exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : dimer.complexes) = ⟨_, src_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]
  exact (hreach c₁).trans (hreach c₂).symm

/-- Global Attractor Conjecture instantiated for nonlinear dimerization `2A ⇌ B` at `(1, 1)`. -/
theorem dimer_globalAttractor_11 :
    ∃! ceq : Fin 2 → ℝ, (∀ s, 0 < ceq s) ∧ ceq - ![1, 1] ∈ dimer.stoichiometricSubspace ∧
      dimer.massActionField kDimer ceq = 0 ∧ dimer.IsComplexBalanced kDimer ceq ∧
      ∀ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 1] →
        (∀ t, 0 ≤ t → HasDerivAt x (dimer.massActionField kDimer (x t)) t) →
        Tendsto x atTop (𝓝 ceq) :=
  globalAttractor_of_hasSingleLinkageClass dimer dimer_hasSingleLinkageClass
    kDimer_pos cDimer_pos dimer_complexBalanced (by intro s; fin_cases s <;> norm_num)

/-! ### Example 4: Autocatalytic network `A + B ⇌ 2A` with boundary equilibrium `(0, 2)` -/

/-- Autocatalytic single-linkage-class network `A + B ⇌ 2A` (`0 = A`, `1 = B`). -/
def autocat : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![1, 1], ![2, 0]]
  prod := ![![2, 0], ![1, 1]]

theorem autocat_complexBalanced :
    autocat.IsComplexBalanced (fun _ => 1) ![1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  simp [ReactionNetwork.rate, autocat, Fin.prod_univ_two, add_comm]

theorem autocat_hasSingleLinkageClass : HasSingleLinkageClass autocat := by
  have hne : Nonempty autocat.complexes := ⟨⟨_, src_mem_complexes 0⟩⟩
  refine ⟨fun c₁ c₂ => ?_⟩
  have hreach (c : autocat.complexes) :
      autocat.linkageGraph.Reachable c ⟨_, src_mem_complexes 0⟩ := by
    obtain ⟨y, hy⟩ := c
    obtain ⟨r, hr | hr⟩ := mem_complexes.mp hy <;> fin_cases r
    · have hEq : (⟨y, hy⟩ : autocat.complexes) = ⟨_, src_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]
    · have hEq : (⟨y, hy⟩ : autocat.complexes) = ⟨_, prod_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]; exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : autocat.complexes) = ⟨_, prod_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]; exact (src_reachable_prod 0).symm
    · have hEq : (⟨y, hy⟩ : autocat.complexes) = ⟨_, src_mem_complexes 0⟩ := Subtype.ext hr.symm
      rw [hEq]
  exact (hreach c₁).trans (hreach c₂).symm

/-- `(0, 2)` is a genuine boundary equilibrium of `A + B ⇌ 2A` lying in the same stoichiometric
compatibility class as `(1, 1)`. -/
theorem autocat_boundary_equilibrium :
    autocat.massActionField (fun _ => 1) ![0, 2] = 0 ∧
      (![0, 2] : Fin 2 → ℝ) - ![1, 1] ∈ autocat.stoichiometricSubspace := by
  refine ⟨?_, ?_⟩
  · ext s
    fin_cases s <;>
      simp [ReactionNetwork.massActionField, autocat, Fin.sum_univ_two, Fin.prod_univ_two]
  · have hmem : (fun s => (autocat.prod 1 s : ℝ) - autocat.src 1 s) ∈
        autocat.stoichiometricSubspace := Submodule.subset_span ⟨1, rfl⟩
    convert hmem using 1
    ext s
    fin_cases s <;> norm_num [autocat]

/-- Despite the boundary equilibrium `(0, 2)` in the same compatibility class, every positive
trajectory of `A + B ⇌ 2A` starting at `(1/2, 3/2)` is uniformly repelled from the boundary and
converges to `(1, 1)`. -/
theorem autocat_repels_boundary_and_converges {x : ℝ → Fin 2 → ℝ} (hx0 : x 0 = ![1 / 2, 3 / 2])
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (autocat.massActionField (fun _ => 1) (x t)) t) :
    (∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s) ∧
      (∀ y, MapClusterPt y atTop x → ∀ s, 0 < y s) ∧
      Tendsto x atTop (𝓝 ![1, 1]) := by
  have hk : ∀ r : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) r := by simp
  have hc : ∀ s : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hpos0 : ∀ s : Fin 2, 0 < x 0 s := by
    rw [hx0]; intro s; fin_cases s <;> norm_num
  have hclass : (![1, 1] : Fin 2 → ℝ) - x 0 ∈ autocat.stoichiometricSubspace := by
    rw [hx0]
    have h0 : (fun s => (autocat.prod 0 s : ℝ) - autocat.src 0 s) ∈
        autocat.stoichiometricSubspace := Submodule.subset_span ⟨0, rfl⟩
    have hsmul := autocat.stoichiometricSubspace.smul_mem (1 / 2 : ℝ) h0
    convert hsmul using 1
    ext s
    fin_cases s <;> norm_num [autocat]
  have heq : autocat.massActionField (fun _ => 1) ![1, 1] = 0 :=
    autocat.massActionField_eq_zero_of_isComplexBalanced autocat_complexBalanced
  exact ⟨persistent_of_hasSingleLinkageClass autocat autocat_hasSingleLinkageClass hk hc
      autocat_complexBalanced hx hpos0,
    fun y hy => no_boundary_clusterPt_of_hasSingleLinkageClass autocat
      autocat_hasSingleLinkageClass hk hc autocat_complexBalanced hx hpos0 hy,
    tendsto_equilibrium_of_hasSingleLinkageClass autocat autocat_hasSingleLinkageClass hk hc
      autocat_complexBalanced hx hpos0 hc hclass heq⟩

/-! ### Axiom verification for every main theorem -/

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.hasSingleLinkageClass_iff_numLinkageClasses_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.hasSingleLinkageClass_iff_numLinkageClasses_eq_one

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.isWeaklyReversible_of_isComplexBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.isWeaklyReversible_of_isComplexBalanced

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.stronglyConnected_of_hasSingleLinkageClass_of_isComplexBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.stronglyConnected_of_hasSingleLinkageClass_of_isComplexBalanced

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.pos_of_pos_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.pos_of_pos_zero

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.bounded_of_isComplexBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.bounded_of_isComplexBalanced

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.exists_global_solution_of_isComplexBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.exists_global_solution_of_isComplexBalanced

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.persistent_of_hasSingleLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.persistent_of_hasSingleLinkageClass

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.no_boundary_clusterPt_of_hasSingleLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.no_boundary_clusterPt_of_hasSingleLinkageClass

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.tendsto_equilibrium_of_hasSingleLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.tendsto_equilibrium_of_hasSingleLinkageClass

/--
info: 'Domains.Biology.Dynamics.AndersonSingleLinkageGAC.globalAttractor_of_hasSingleLinkageClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.AndersonSingleLinkageGAC.globalAttractor_of_hasSingleLinkageClass

end DomainsTest.Biology.Dynamics.AndersonSingleLinkageGAC
