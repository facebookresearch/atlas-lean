/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Product theorem for independent regulatory modules

The independent rates and terminal products describe the stationary distributions
of two modules whose transition rates do not depend on the other coordinate.

## Main results

* `WantedExt.Biology.ProductIndependentRegulatoryModulesWanted.independentRates`
  defines transitions that change one coordinate.
* `WantedExt.Biology.ProductIndependentRegulatoryModulesWanted.IsSteadyProbability`
  specifies normalized nonnegative stationary vectors.
* `WantedExt.Biology.ProductIndependentRegulatoryModulesWanted.terminalProducts`
  forms products of the terminal-component tree-weight vectors.
* [`WantedExt.Biology.ProductIndependentRegulatoryModulesWanted.product_theorem_independent_regulatory_modules`](https://doi.org/10.1186/s12915-014-0102-4)
  describes the product kernel, its unique expansions, and stationary probabilities.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Independence and the product theorem", Equation 14, Figure 9, and Additional file 1 B,
https://doi.org/10.1186/s12915-014-0102-4.
-/

@[expose] public section

namespace WantedExt.Biology.ProductIndependentRegulatoryModulesWanted

open Matrix
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- Independent transitions change one coordinate and retain that module's rate.
Parallel edge labels are represented by their summed rates, as in `laplacian`. -/
def independentRates {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ) (p q : V × U) : ℝ :=
  (if p.2 = q.2 then W p.1 q.1 else 0) +
    (if p.1 = q.1 then Z p.2 q.2 else 0)

/-- A normalized nonnegative steady-state microstate distribution. -/
def IsSteadyProbability {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧ laplacian W *ᵥ u = 0

/-- Products of the existing terminal-component tree-weight vectors. -/
noncomputable def terminalProducts {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (t : {C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D})
    (p : V × U) : ℝ :=
  terminalBasis W t.1.val p.1 * terminalBasis Z t.2.val p.2

private theorem independent_nonneg {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hZ : ∀ i j, 0 ≤ Z i j) (p q : V × U) :
    0 ≤ independentRates W Z p q := by
  unfold independentRates
  apply add_nonneg
  · split_ifs
    · exact hW _ _
    · exact le_rfl
  · split_ifs
    · exact hZ _ _
    · exact le_rfl

private theorem independent_diag {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0) (p : V × U) :
    independentRates W Z p p = 0 := by
  simp [independentRates, hW, hZ]

private theorem laplacian_entry {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i, W i i = 0) (i k : V) :
    laplacian W i k = if i = k then -∑ a, W k a else W k i := by
  simp only [laplacian, Finset.sum_erase_eq_sub (Finset.mem_univ k), hW, sub_zero]

private theorem independent_laplacian_entry {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0) (i k : V) (j l : U) :
    laplacian (independentRates W Z) (i, j) (k, l) =
      (if j = l then laplacian W i k else 0) +
        (if i = k then laplacian Z j l else 0) := by
  rw [laplacian_entry _ (independent_diag W Z hW hZ),
    laplacian_entry W hW, laplacian_entry Z hZ]
  simp only [Fintype.sum_prod_type, independentRates, Prod.mk.injEq,
    Finset.sum_add_distrib]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [hik, hjl, Finset.sum_ite_eq, eq_comm, add_comm]

private theorem independent_action {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (u : V × U → ℝ) (i : V) (j : U) :
    (laplacian (independentRates W Z) *ᵥ u) (i, j) =
      (laplacian W *ᵥ fun k => u (k, j)) i +
        (laplacian Z *ᵥ fun l => u (i, l)) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    independent_laplacian_entry W Z hW hZ, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq]

private theorem stationary_product {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (a : V → ℝ) (b : U → ℝ) (ha : laplacian W *ᵥ a = 0)
    (hb : laplacian Z *ᵥ b = 0) :
    laplacian (independentRates W Z) *ᵥ (fun p => a p.1 * b p.2) = 0 := by
  funext p
  rcases p with ⟨i, j⟩
  rw [independent_action W Z hW hZ]
  have h₁ : (laplacian W *ᵥ fun k => a k * b j) i =
      (laplacian W *ᵥ a) i * b j := by
    simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
  have h₂ : (laplacian Z *ᵥ fun l => a i * b l) j =
      a i * (laplacian Z *ᵥ b) j := by
    simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, mul_left_comm]
  simp [h₁, h₂, ha, hb]

private theorem independent_reaches {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0) (p q : V × U) :
    Relation.ReflTransGen (fun a b => 0 < independentRates W Z a b) p q ↔
      Relation.ReflTransGen (fun a b => 0 < W a b) p.1 q.1 ∧
        Relation.ReflTransGen (fun a b => 0 < Z a b) p.2 q.2 := by
  constructor
  · intro h
    constructor
    · apply Relation.ReflTransGen.lift' Prod.fst _ _ _ h
      intro a b hab
      change Relation.ReflTransGen (fun a b => 0 < W a b) a.1 b.1
      by_cases he : a.1 = b.1
      · rw [he]
      · apply Relation.ReflTransGen.single
        by_cases hj : a.2 = b.2
        · simpa [independentRates, he, hj] using hab
        · simp [independentRates, he, hj] at hab
    · apply Relation.ReflTransGen.lift' Prod.snd _ _ _ h
      intro a b hab
      change Relation.ReflTransGen (fun a b => 0 < Z a b) a.2 b.2
      by_cases he : a.2 = b.2
      · rw [he]
      · apply Relation.ReflTransGen.single
        by_cases hi : a.1 = b.1
        · simpa [independentRates, he, hi] using hab
        · simp [independentRates, he, hi] at hab
  · rintro ⟨hp, hq⟩
    have h₁ : Relation.ReflTransGen (fun a b => 0 < independentRates W Z a b)
        p (q.1, p.2) := by
      apply Relation.ReflTransGen.lift (fun i => (i, p.2)) _ _ _ hp
      intro a b hab
      change 0 < independentRates W Z (a, p.2) (b, p.2)
      simpa [independentRates, hZ] using hab
    have h₂ : Relation.ReflTransGen (fun a b => 0 < independentRates W Z a b)
        (q.1, p.2) q := by
      apply Relation.ReflTransGen.lift (fun j => (q.1, j)) _ _ _ hq
      intro a b hab
      change 0 < independentRates W Z (q.1, a) (q.1, b)
      simpa [independentRates, hW] using hab
    exact h₁.trans h₂

private theorem rate_reaches {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i, W i i = 0) (i j : V) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < rateMatrix W a b) i j ↔
      Relation.ReflTransGen (fun a b => 0 < W a b) i j := by
  constructor
  · apply Relation.ReflTransGen.mono
    intro a b h
    simpa [rateMatrix, h.1] using h.2
  · apply Relation.ReflTransGen.mono
    intro a b h
    have hab : a ≠ b := by
      rintro rfl
      simp [hW] at h
    exact ⟨hab, by simpa [rateMatrix, hab] using h⟩

private theorem independent_irreducible {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (hWi : IsIrreducible (rateMatrix W)) (hZi : IsIrreducible (rateMatrix Z)) :
    IsIrreducible (rateMatrix (independentRates W Z)) := by
  intro p q
  apply (rate_reaches _ (independent_diag W Z hW hZ) p q).2
  exact (independent_reaches W Z hW hZ p q).2
    ⟨(rate_reaches W hW _ _).1 (hWi _ _), (rate_reaches Z hZ _ _).1 (hZi _ _)⟩

private theorem independent_terminal {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (C : Set V) (D : Set U) (hC : IsTerminal W C) (hD : IsTerminal Z D) :
    IsTerminal (independentRates W Z) (C ×ˢ D) := by
  obtain ⟨i, hi⟩ := hC.1.1
  obtain ⟨j, hj⟩ := hD.1.1
  refine ⟨⟨⟨(i, j), hi, hj⟩, ?_, ?_⟩, ?_⟩
  · intro p hp q hq
    have h₁ := hC.1.2.1 p.1 hp.1 q.1 hq.1
    have h₂ := hD.1.2.1 p.2 hp.2 q.2 hq.2
    exact ⟨(independent_reaches W Z hW hZ _ _).2 ⟨h₁.1, h₂.1⟩,
      (independent_reaches W Z hW hZ _ _).2 ⟨h₁.2, h₂.2⟩⟩
  · intro p hp q hpq
    have h₁ := (independent_reaches W Z hW hZ _ _).1 hpq.1
    have h₂ := (independent_reaches W Z hW hZ _ _).1 hpq.2
    exact ⟨hC.1.2.2 p.1 hp.1 q.1 ⟨h₁.1, h₂.1⟩,
      hD.1.2.2 p.2 hp.2 q.2 ⟨h₁.2, h₂.2⟩⟩
  · intro p hp q hpq
    constructor
    · by_cases hiq : p.1 = q.1
      · simpa [← hiq] using hp.1
      · apply hC.2 p.1 hp.1 q.1
        by_cases hjq : p.2 = q.2
        · simpa [independentRates, hiq, hjq] using hpq
        · simp [independentRates, hiq, hjq] at hpq
    · by_cases hjq : p.2 = q.2
      · simpa [← hjq] using hp.2
      · apply hD.2 p.2 hp.2 q.2
        by_cases hiq : p.1 = q.1
        · simpa [independentRates, hiq, hjq] using hpq
        · simp [independentRates, hiq, hjq] at hpq

private theorem terminal_rectangle {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (E : Set (V × U)) (hE : IsTerminal (independentRates W Z) E) :
    ∃ C D, IsTerminal W C ∧ IsTerminal Z D ∧ E = C ×ˢ D := by
  let C := Prod.fst '' E
  let D := Prod.snd '' E
  obtain ⟨p, hp⟩ := hE.1.1
  have hC : IsTerminal W C := by
    refine ⟨⟨⟨p.1, p, hp, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro i ⟨a, ha, rfl⟩ k ⟨b, hb, rfl⟩
      have hab := hE.1.2.1 a ha b hb
      exact ⟨((independent_reaches W Z hW hZ _ _).1 hab.1).1,
        ((independent_reaches W Z hW hZ _ _).1 hab.2).1⟩
    · rintro i ⟨a, ha, rfl⟩ k hik
      have hak : SameSCC (independentRates W Z) a (k, a.2) :=
        ⟨(independent_reaches W Z hW hZ _ _).2 ⟨hik.1, .refl⟩,
          (independent_reaches W Z hW hZ _ _).2 ⟨hik.2, .refl⟩⟩
      exact ⟨(k, a.2), hE.1.2.2 a ha _ hak, rfl⟩
    · rintro i ⟨a, ha, rfl⟩ k hik
      exact ⟨(k, a.2), hE.2 a ha _ (by simpa [independentRates, hZ] using hik), rfl⟩
  have hD : IsTerminal Z D := by
    refine ⟨⟨⟨p.2, p, hp, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro j ⟨a, ha, rfl⟩ l ⟨b, hb, rfl⟩
      have hab := hE.1.2.1 a ha b hb
      exact ⟨((independent_reaches W Z hW hZ _ _).1 hab.1).2,
        ((independent_reaches W Z hW hZ _ _).1 hab.2).2⟩
    · rintro j ⟨a, ha, rfl⟩ l hjl
      have hal : SameSCC (independentRates W Z) a (a.1, l) :=
        ⟨(independent_reaches W Z hW hZ _ _).2 ⟨.refl, hjl.1⟩,
          (independent_reaches W Z hW hZ _ _).2 ⟨.refl, hjl.2⟩⟩
      exact ⟨(a.1, l), hE.1.2.2 a ha _ hal, rfl⟩
    · rintro j ⟨a, ha, rfl⟩ l hjl
      exact ⟨(a.1, l), hE.2 a ha _ (by simpa [independentRates, hW] using hjl), rfl⟩
  refine ⟨C, D, hC, hD, ?_⟩
  ext q
  constructor
  · intro hq
    exact ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
  · rintro ⟨⟨a, ha, haq⟩, ⟨b, hb, hbq⟩⟩
    have hpa := hE.1.2.1 p hp a ha
    have hpb := hE.1.2.1 p hp b hb
    have h₁ := (independent_reaches W Z hW hZ _ _).1 hpa.1
    have h₂ := (independent_reaches W Z hW hZ _ _).1 hpb.1
    have h₃ := (independent_reaches W Z hW hZ _ _).1 hpa.2
    have h₄ := (independent_reaches W Z hW hZ _ _).1 hpb.2
    apply hE.1.2.2 p hp q
    exact ⟨(independent_reaches W Z hW hZ _ _).2
        ⟨by simpa [haq] using h₁.1, by simpa [hbq] using h₂.2⟩,
      (independent_reaches W Z hW hZ _ _).2
        ⟨by simpa [haq] using h₃.1, by simpa [hbq] using h₄.2⟩⟩

private theorem basis_of_partition {I X : Type*} [Finite I]
    (K : Submodule ℝ (X → ℝ)) (f : I → X → ℝ) (S : I → Set X)
    (hne : ∀ i, (S i).Nonempty) (hpos : ∀ i x, x ∈ S i → 0 < f i x)
    (hzero : ∀ i x, x ∉ S i → f i x = 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hmem : ∀ i, f i ∈ K)
    (hlocal : ∀ u : K, ∃ a : I → ℝ, ∀ i x, x ∈ S i → u.val x = a i * f i x)
    (hsupport : ∀ u : K, ∀ x, (∀ i, x ∉ S i) → u.val x = 0) :
    ∃ b : Module.Basis I ℝ K, ∀ i, (b i : X → ℝ) = f i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let v : I → K := fun i => ⟨f i, hmem i⟩
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨x, hx⟩ := hne i
    have he : (∑ j ∈ s, g j * f j x) = 0 := by
      simpa [v] using congrArg (fun u : K => u.val x) hg
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (hpos i x hx).ne'
    · intro j _ hji
      rw [hzero j x (fun hj => Set.disjoint_left.mp (hdisj j i hji) hj hx), mul_zero]
    · exact fun hni => (hni hi).elim
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro u _
    obtain ⟨a, ha⟩ := hlocal u
    have he : (∑ i, a i • v i) = u := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases hx : ∃ i, x ∈ S i
      · obtain ⟨i, hi⟩ := hx
        rw [Finset.sum_eq_single i]
        · exact (ha i x hi).symm
        · intro j _ hji
          change a j * f j x = 0
          rw [hzero j x (fun hj => Set.disjoint_left.mp (hdisj j i hji) hj hi), mul_zero]
        · simp
      · rw [hsupport u x (by simpa using hx)]
        apply Finset.sum_eq_zero
        intro i _
        change a i * f i x = 0
        rw [hzero i x (fun hi => hx ⟨i, hi⟩), mul_zero]
    rw [← he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun i => by simp [Module.Basis.mk_apply, v]⟩

private theorem product_basis {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] [Nonempty V] [Nonempty U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hWd : ∀ i, W i i = 0) (hZd : ∀ j, Z j j = 0)
    (hWn : ∀ i j, 0 ≤ W i j) (hZn : ∀ i j, 0 ≤ Z i j) :
    ∃ b : Module.Basis
        ({C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}) ℝ
        (LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))),
      ∀ t, (b t : V × U → ℝ) = terminalProducts W Z t := by
  classical
  let T := {C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}
  let S : T → Set (V × U) := fun t => t.1.val ×ˢ t.2.val
  let K := LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))
  let : Fintype T := Fintype.ofFinite T
  obtain ⟨_, _, _, _, _, _, hWdis, hWterm, _, _⟩ :=
    laplacian_dynamics_matrix_tree_steady_states.{_, 0} (Classical.arbitrary V) W hWd hWn
  obtain ⟨_, _, _, _, _, _, hZdis, hZterm, _, _⟩ :=
    laplacian_dynamics_matrix_tree_steady_states.{_, 0} (Classical.arbitrary U) Z hZd hZn
  obtain ⟨_, _, _, _, _, _, _, _, hPsup, hPprop⟩ :=
    laplacian_dynamics_matrix_tree_steady_states.{_, 0} (Classical.arbitrary (V × U))
      (independentRates W Z) (independent_diag W Z hWd hZd)
      (independent_nonneg W Z hWn hZn)
  have hne : ∀ t : T, (S t).Nonempty := fun t =>
    Set.Nonempty.prod t.1.property.1.1 t.2.property.1.1
  have hp : ∀ (t : T) p, p ∈ S t → 0 < terminalProducts W Z t p := by
    intro t p hp
    exact mul_pos ((hWterm _ t.1.property).1 _ hp.1)
      ((hZterm _ t.2.property).1 _ hp.2)
  have hz : ∀ (t : T) p, p ∉ S t → terminalProducts W Z t p = 0 := by
    intro t p hp
    by_cases hi : p.1 ∈ t.1.val
    · have hj : p.2 ∉ t.2.val := fun hj => hp ⟨hi, hj⟩
      simp [terminalProducts, (hZterm _ t.2.property).2.1 _ hj]
    · simp [terminalProducts, (hWterm _ t.1.property).2.1 _ hi]
  have hd : ∀ t s : T, t ≠ s → Disjoint (S t) (S s) := by
    intro t s hts
    apply Set.disjoint_left.mpr
    intro p ht hs
    by_cases h₁ : t.1 = s.1
    · have h₂ : t.2.val ≠ s.2.val := fun he => hts (Prod.ext h₁ (Subtype.ext he))
      exact Set.disjoint_left.mp (hZdis _ _ t.2.property s.2.property h₂) ht.2 hs.2
    · have he : t.1.val ≠ s.1.val := fun he => h₁ (Subtype.ext he)
      exact Set.disjoint_left.mp (hWdis _ _ t.1.property s.1.property he) ht.1 hs.1
  have hstat : ∀ t : T, laplacian (independentRates W Z) *ᵥ terminalProducts W Z t = 0 := by
    intro t
    exact stationary_product W Z hWd hZd _ _
      (hWterm _ t.1.property).2.2 (hZterm _ t.2.property).2.2
  apply basis_of_partition K (terminalProducts W Z) S hne hp hz hd
    (fun t => hstat t)
  · intro u
    choose c hc using fun t : T => hPprop u u.property (S t)
      (independent_terminal W Z hWd hZd _ _ t.1.property t.2.property)
    choose d hd using fun t : T => hPprop (terminalProducts W Z t) (hstat t) (S t)
      (independent_terminal W Z hWd hZd _ _ t.1.property t.2.property)
    have hdn : ∀ t, d t ≠ 0 := by
      intro t he
      obtain ⟨p, hpt⟩ := hne t
      have h := hd t p hpt
      rw [he, zero_mul] at h
      exact (hp t p hpt).ne' h
    refine ⟨fun t => c t / d t, ?_⟩
    intro t p hpt
    rw [hc t p hpt, hd t p hpt]
    field_simp [hdn]
  · intro u p hp
    apply hPsup u u.property p
    intro E hE hpE
    obtain ⟨C, D, hC, hD, hEq⟩ := terminal_rectangle W Z hWd hZd E hE
    apply hp (⟨C, hC⟩, ⟨D, hD⟩)
    simpa [S, ← hEq] using hpE

private theorem basis_unique_expansion {I X : Type*} (K : Submodule ℝ (X → ℝ))
    (f : I → X → ℝ) (b : Module.Basis I ℝ K) (hb : ∀ i, (b i : X → ℝ) = f i)
    (u : X → ℝ) : u ∈ K ↔ ∃! a : I →₀ ℝ, Finsupp.linearCombination ℝ f a = u := by
  have hcoe : ∀ a : I →₀ ℝ,
      ((Finsupp.linearCombination ℝ b a : K) : X → ℝ) =
        Finsupp.linearCombination ℝ f a := by
    intro a
    funext x
    simp [Finsupp.linearCombination_apply, Finsupp.sum, hb]
  constructor
  · intro hu
    refine ⟨b.repr ⟨u, hu⟩, ?_, ?_⟩
    · change Finsupp.linearCombination ℝ f (b.repr ⟨u, hu⟩) = u
      rw [← hcoe]
      exact congrArg Subtype.val (b.linearCombination_repr ⟨u, hu⟩)
    · intro a ha
      have he : Finsupp.linearCombination ℝ b a = ⟨u, hu⟩ :=
        Subtype.ext ((hcoe a).trans ha)
      rw [← b.repr_linearCombination a, he]
  · rintro ⟨a, ha, _⟩
    rw [← ha, ← hcoe]
    exact (Finsupp.linearCombination ℝ b a).property

private theorem irreducible_kernel_basis {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (W : V → V → ℝ) (hWd : ∀ i, W i i = 0)
    (hWn : ∀ i j, 0 ≤ W i j) (hWi : IsIrreducible (rateMatrix W))
    (f : V → ℝ) (hf : ∀ i, 0 < f i) (hfs : laplacian W *ᵥ f = 0) :
    ∃ b : Module.Basis (Fin 1) ℝ (LinearMap.ker (Matrix.mulVecLin (laplacian W))),
      (b 0 : V → ℝ) = f := by
  classical
  have hprop := ((laplacian_dynamics_matrix_tree_steady_states.{_, 0}
    (Classical.arbitrary V) W hWd hWn).2.2.1 hWi).2.2.1
  let K := LinearMap.ker (Matrix.mulVecLin (laplacian W))
  obtain ⟨b, hb⟩ := basis_of_partition K (fun _ : Fin 1 => f) (fun _ => Set.univ)
    (fun _ => Set.univ_nonempty) (fun _ i _ => hf i) (fun _ i hi => (hi trivial).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hfs) (by
      intro u
      obtain ⟨c, hc⟩ := hprop u u.property
      obtain ⟨d, hd⟩ := hprop f hfs
      have hdn : d ≠ 0 := by
        intro he
        have h := hd (Classical.arbitrary V)
        rw [he, zero_mul] at h
        exact (hf _).ne' h
      refine ⟨fun _ => c / d, ?_⟩
      intro _ i _
      rw [hc i, hd i]
      field_simp [hdn]) (fun _ i hi => (hi 0 trivial).elim)
  exact ⟨b, hb 0⟩

private theorem irreducible_probability {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (W : V → V → ℝ) (hWd : ∀ i, W i i = 0)
    (hWn : ∀ i j, 0 ≤ W i j) (hWi : IsIrreducible (rateMatrix W)) :
    ∃! u : V → ℝ, IsSteadyProbability W u := by
  classical
  obtain ⟨hpos, _, hprop, p, hp, _⟩ :=
    (laplacian_dynamics_matrix_tree_steady_states.{_, 0}
      (Classical.arbitrary V) W hWd hWn).2.2.1 hWi
  have hz : 0 < ∑ j, treeWeight (rateMatrix W) j :=
    Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  refine ⟨p, ⟨fun j => (hp.1 j).le, hp.2.1, hp.2.2.1⟩, ?_⟩
  intro u hu
  obtain ⟨c, hc⟩ := hprop u hu.2.2
  have hs : c * (∑ j, treeWeight (rateMatrix W) j) = 1 := by
    simpa [hc, ← Finset.mul_sum] using hu.2.1
  have he : c = 1 / (∑ j, treeWeight (rateMatrix W) j) :=
    (eq_div_iff hz.ne').2 hs
  funext j
  rw [hc j, he, hp.2.2.2 j]
  ring

private theorem probability_product {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW : ∀ i, W i i = 0) (hZ : ∀ j, Z j j = 0)
    (a : V → ℝ) (b : U → ℝ) (ha : IsSteadyProbability W a)
    (hb : IsSteadyProbability Z b) :
    IsSteadyProbability (independentRates W Z) (fun p => a p.1 * b p.2) := by
  refine ⟨fun p => mul_nonneg (ha.1 p.1) (hb.1 p.2), ?_,
    stationary_product W Z hW hZ a b ha.2.2 hb.2.2⟩
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, ha.2.1, hb.2.1]

private theorem nonfactorizing_probability {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] [Nonempty V] [Nonempty U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hWd : ∀ i, W i i = 0) (hZd : ∀ j, Z j j = 0)
    (hWn : ∀ i j, 0 ≤ W i j) (hZn : ∀ i j, 0 ≤ Z i j)
    (C₁ C₂ : Set V) (D₁ D₂ : Set U)
    (hC₁ : IsTerminal W C₁) (hC₂ : IsTerminal W C₂) (hC : C₁ ≠ C₂)
    (hD₁ : IsTerminal Z D₁) (hD₂ : IsTerminal Z D₂) (hD : D₁ ≠ D₂) :
    ∃ u : V × U → ℝ, IsSteadyProbability (independentRates W Z) u ∧
      ¬ ∃ (a : V → ℝ) (b : U → ℝ), ∀ i j, u (i, j) = a i * b j := by
  classical
  obtain ⟨_, _, _, _, _, _, hWdis, hWterm, _, _⟩ :=
    laplacian_dynamics_matrix_tree_steady_states.{_, 0} (Classical.arbitrary V) W hWd hWn
  obtain ⟨_, _, _, _, _, _, hZdis, hZterm, _, _⟩ :=
    laplacian_dynamics_matrix_tree_steady_states.{_, 0} (Classical.arbitrary U) Z hZd hZn
  obtain ⟨i₁, hi₁⟩ := hC₁.1.1
  obtain ⟨i₂, hi₂⟩ := hC₂.1.1
  obtain ⟨j₁, hj₁⟩ := hD₁.1.1
  obtain ⟨j₂, hj₂⟩ := hD₂.1.1
  have hi₁' : i₁ ∉ C₂ := fun h => Set.disjoint_left.mp (hWdis _ _ hC₁ hC₂ hC) hi₁ h
  have hi₂' : i₂ ∉ C₁ := fun h => Set.disjoint_left.mp (hWdis _ _ hC₁ hC₂ hC) h hi₂
  have hj₁' : j₁ ∉ D₂ := fun h => Set.disjoint_left.mp (hZdis _ _ hD₁ hD₂ hD) hj₁ h
  have hj₂' : j₂ ∉ D₁ := fun h => Set.disjoint_left.mp (hZdis _ _ hD₁ hD₂ hD) h hj₂
  let f₁ : V × U → ℝ := fun p => terminalBasis W C₁ p.1 * terminalBasis Z D₁ p.2
  let f₂ : V × U → ℝ := fun p => terminalBasis W C₂ p.1 * terminalBasis Z D₂ p.2
  let v := f₁ + f₂
  have hWb : ∀ C, IsTerminal W C → ∀ i, 0 ≤ terminalBasis W C i := by
    intro C hC i
    by_cases hi : i ∈ C
    · exact ((hWterm C hC).1 i hi).le
    · rw [(hWterm C hC).2.1 i hi]
  have hZb : ∀ D, IsTerminal Z D → ∀ j, 0 ≤ terminalBasis Z D j := by
    intro D hD j
    by_cases hj : j ∈ D
    · exact ((hZterm D hD).1 j hj).le
    · rw [(hZterm D hD).2.1 j hj]
  have hvn : ∀ p, 0 ≤ v p := fun p =>
    add_nonneg (mul_nonneg (hWb C₁ hC₁ p.1) (hZb D₁ hD₁ p.2))
      (mul_nonneg (hWb C₂ hC₂ p.1) (hZb D₂ hD₂ p.2))
  have hvs : laplacian (independentRates W Z) *ᵥ v = 0 := by
    rw [Matrix.mulVec_add,
      stationary_product W Z hWd hZd _ _ (hWterm C₁ hC₁).2.2 (hZterm D₁ hD₁).2.2,
      stationary_product W Z hWd hZd _ _ (hWterm C₂ hC₂).2.2 (hZterm D₂ hD₂).2.2,
      add_zero]
  have hv₁ : 0 < v (i₁, j₁) := by
    have hp := mul_pos ((hWterm C₁ hC₁).1 i₁ hi₁) ((hZterm D₁ hD₁).1 j₁ hj₁)
    simpa [v, f₁, f₂, (hWterm C₂ hC₂).2.1 i₁ hi₁'] using hp
  have hv₂ : 0 < v (i₂, j₂) := by
    have hp := mul_pos ((hWterm C₂ hC₂).1 i₂ hi₂) ((hZterm D₂ hD₂).1 j₂ hj₂)
    simpa [v, f₁, f₂, (hWterm C₁ hC₁).2.1 i₂ hi₂'] using hp
  have hv₁₂ : v (i₁, j₂) = 0 := by
    simp [v, f₁, f₂, (hZterm D₁ hD₁).2.1 j₂ hj₂', (hWterm C₂ hC₂).2.1 i₁ hi₁']
  have hv₂₁ : v (i₂, j₁) = 0 := by
    simp [v, f₁, f₂, (hWterm C₁ hC₁).2.1 i₂ hi₂', (hZterm D₂ hD₂).2.1 j₁ hj₁']
  let m := ∑ p, v p
  have hm : 0 < m := Finset.sum_pos' (fun p _ => hvn p)
    ⟨(i₁, j₁), Finset.mem_univ _, hv₁⟩
  let u : V × U → ℝ := fun p => v p / m
  have hus : IsSteadyProbability (independentRates W Z) u := by
    refine ⟨fun p => div_nonneg (hvn p) hm.le, ?_, ?_⟩
    · dsimp [u]
      rw [← Finset.sum_div]
      exact div_self hm.ne'
    · have he : u = m⁻¹ • v := by
        funext p
        simp [u, div_eq_mul_inv, mul_comm]
      rw [he, Matrix.mulVec_smul, hvs, smul_zero]
  refine ⟨u, hus, ?_⟩
  rintro ⟨a, b, hab⟩
  have he : u (i₁, j₁) * u (i₂, j₂) = u (i₁, j₂) * u (i₂, j₁) := by
    rw [hab i₁ j₁, hab i₂ j₂, hab i₁ j₂, hab i₂ j₁]
    ring
  have hp : 0 < u (i₁, j₁) * u (i₂, j₂) :=
    mul_pos (div_pos hv₁ hm) (div_pos hv₂ hm)
  exact hp.ne' (by simpa [u, hv₁₂, hv₂₁] using he)

/-- **Product theorem for independent regulatory modules.** The factors have finite,
nonempty state spaces, nonnegative summed transition rates, and no self-transitions.
The product graph has exactly the one-coordinate transitions of `independentRates`,
whose labels do not depend on the other coordinate. No equilibrium or detailed-balance
assumption is made.

Products of terminal-component tree-weight vectors form a basis of the product
Laplacian's kernel, and every steady state has a unique expansion in these products. If
both factors are strongly connected, the product is strongly connected; the product of
their matrix-tree vectors is a basis vector of its one-dimensional kernel. In that case
each factor and the product have a unique steady-state probability distribution, and
these distributions factorize coordinatewise. Without strong connectivity, mixtures need
not factorize: if each factor has at least two terminal components, a nonfactorizing
steady-state probability distribution exists.

The source does not prove that a nonfactorizing steady-state probability distribution
exists when each factor has at least two terminal components; that clause is derived
here.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Independence and the product theorem", Equation 14, Figure 9, and Additional file 1 B,
https://doi.org/10.1186/s12915-014-0102-4. -/
public theorem product_theorem_independent_regulatory_modules
    {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] [Nonempty V] [Nonempty U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW_diag : ∀ i, W i i = 0) (hZ_diag : ∀ j, Z j j = 0)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hZ_nonneg : ∀ i j, 0 ≤ Z i j) :
    (∃ b : Module.Basis
        ({C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}) ℝ
        (LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))),
      ∀ t, (b t : V × U → ℝ) = terminalProducts W Z t) ∧
    (∀ u : V × U → ℝ, laplacian (independentRates W Z) *ᵥ u = 0 ↔
      ∃! a : ({C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}) →₀ ℝ,
        Finsupp.linearCombination ℝ (terminalProducts W Z) a = u) ∧
    (IsIrreducible (rateMatrix W) → IsIrreducible (rateMatrix Z) →
      IsIrreducible (rateMatrix (independentRates W Z)) ∧
      (∃ b : Module.Basis (Fin 1) ℝ
          (LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))),
        (b 0 : V × U → ℝ) =
          fun p => treeWeight (rateMatrix W) p.1 * treeWeight (rateMatrix Z) p.2) ∧
      (∃! u : V → ℝ, IsSteadyProbability W u) ∧
      (∃! u : U → ℝ, IsSteadyProbability Z u) ∧
      (∃! u : V × U → ℝ, IsSteadyProbability (independentRates W Z) u) ∧
      ∀ (uG : V → ℝ) (uH : U → ℝ) (u : V × U → ℝ),
        IsSteadyProbability W uG → IsSteadyProbability Z uH →
        IsSteadyProbability (independentRates W Z) u →
        ∀ i j, u (i, j) = uG i * uH j) ∧
    ((∃ C₁ C₂ : Set V, IsTerminal W C₁ ∧ IsTerminal W C₂ ∧ C₁ ≠ C₂) →
      (∃ D₁ D₂ : Set U, IsTerminal Z D₁ ∧ IsTerminal Z D₂ ∧ D₁ ≠ D₂) →
      ∃ u : V × U → ℝ, IsSteadyProbability (independentRates W Z) u ∧
        ¬ ∃ (uG : V → ℝ) (uH : U → ℝ), ∀ i j, u (i, j) = uG i * uH j)
    := by
  classical
  obtain ⟨b, hb⟩ := product_basis W Z hW_diag hZ_diag hW_nonneg hZ_nonneg
  refine ⟨⟨b, hb⟩, ?_, ?_, ?_⟩
  · intro u
    exact basis_unique_expansion _ (terminalProducts W Z) b hb u
  · intro hWi hZi
    have hPi := independent_irreducible W Z hW_diag hZ_diag hWi hZi
    have hW := (laplacian_dynamics_matrix_tree_steady_states.{_, 0}
      (Classical.arbitrary V) W hW_diag hW_nonneg).2.2.1 hWi
    have hZ := (laplacian_dynamics_matrix_tree_steady_states.{_, 0}
      (Classical.arbitrary U) Z hZ_diag hZ_nonneg).2.2.1 hZi
    obtain ⟨b₁, hb₁⟩ := irreducible_kernel_basis (independentRates W Z)
      (independent_diag W Z hW_diag hZ_diag) (independent_nonneg W Z hW_nonneg hZ_nonneg)
      hPi (fun p => treeWeight (rateMatrix W) p.1 * treeWeight (rateMatrix Z) p.2)
      (fun p => mul_pos (hW.1 p.1) (hZ.1 p.2))
      (stationary_product W Z hW_diag hZ_diag _ _ hW.2.1 hZ.2.1)
    obtain ⟨uP, huP, hunique⟩ := irreducible_probability (independentRates W Z)
      (independent_diag W Z hW_diag hZ_diag) (independent_nonneg W Z hW_nonneg hZ_nonneg) hPi
    refine ⟨hPi, ⟨b₁, hb₁⟩, irreducible_probability W hW_diag hW_nonneg hWi,
      irreducible_probability Z hZ_diag hZ_nonneg hZi, ⟨uP, huP, hunique⟩, ?_⟩
    intro uG uH u hG hH hu i j
    exact congrFun ((hunique u hu).trans
      (hunique _ (probability_product W Z hW_diag hZ_diag uG uH hG hH)).symm) (i, j)
  · rintro ⟨C₁, C₂, hC₁, hC₂, hC⟩ ⟨D₁, D₂, hD₁, hD₂, hD⟩
    exact nonfactorizing_probability W Z hW_diag hZ_diag hW_nonneg hZ_nonneg
      C₁ C₂ D₁ D₂ hC₁ hC₂ hC hD₁ hD₂ hD


end WantedExt.Biology.ProductIndependentRegulatoryModulesWanted
