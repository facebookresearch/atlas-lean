/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.SimpleSubmoduleComplement
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.SimpleModule.Rank

/-! # Tests for choosing a complement from a family of simple submodules -/

open MathlibExt.Algebra.SimpleSubmoduleComplementWanted

namespace MathlibExtTest.Algebra.SimpleSubmoduleComplement

private lemma isSimple_span_singleton {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : IsSimpleModule F (Submodule.span F ({v} : Set V)) := by
  have : Nontrivial (Submodule.span F ({v} : Set V)) :=
    ⟨⟨⟨v, Submodule.subset_span (Set.mem_singleton v)⟩, 0, fun h =>
      hv (congrArg Subtype.val h)⟩⟩
  refine isSimpleModule_iff_finrank_eq_one.mpr ?_
  exact finrank_span_singleton hv

-- Redundant family of 3 lines in `ℚ²` spanning `⊤`, complementing a line `W`.
example :
    let e0 : Fin 2 → ℚ := Pi.single 0 1
    let e1 : Fin 2 → ℚ := Pi.single 1 1
    let S : Fin 3 → Submodule ℚ (Fin 2 → ℚ) :=
      ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}, Submodule.span ℚ {e0 + e1}]
    let W : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e0 + e1}
    ∃ J : Set (Fin 3), iSupIndep (fun j : J => S j) ∧ IsCompl W (⨆ j : J, S j) ∧
      (∀ i : Fin 3, i ∈ J → S i ≠ W) := by
  let e0 : Fin 2 → ℚ := Pi.single 0 1
  let e1 : Fin 2 → ℚ := Pi.single 1 1
  let S : Fin 3 → Submodule ℚ (Fin 2 → ℚ) :=
    ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}, Submodule.span ℚ {e0 + e1}]
  let W : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e0 + e1}
  have he0 : e0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [e0] at this
  have he1 : e1 ≠ 0 := fun h => by
    have := congrFun h 1
    simp [e1] at this
  have he01 : e0 + e1 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [e0, e1] at this
  have hsimple : ∀ i : Fin 3, IsSimpleModule ℚ (S i) := by
    intro i
    fin_cases i
    · exact isSimple_span_singleton he0
    · exact isSimple_span_singleton he1
    · exact isSimple_span_singleton he01
  have hsum : (⨆ i : Fin 3, S i) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • e0 + x 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact le_iSup S 0 (Submodule.subset_span (Set.mem_singleton e0))
    · exact le_iSup S 1 (Submodule.subset_span (Set.mem_singleton e1))
  obtain ⟨J, hJ_ind, hJ_compl⟩ :=
    exists_iSupIndep_isCompl ℚ ℚ (Fin 2 → ℚ) (Fin 3) S hsimple hsum W
  refine ⟨J, hJ_ind, hJ_compl, ?_⟩
  intro i hi hEq
  have hmem : e0 + e1 ∈ W ⊓ ⨆ j : J, S j := by
    refine ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
    refine le_iSup (fun j : J => S j) ⟨i, hi⟩ ?_
    have hEq' : S i = W := hEq
    rw [hEq']
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [disjoint_iff.mp hJ_compl.disjoint, Submodule.mem_bot] at hmem
  exact he01 hmem

-- Redundant 3-line family with `W = ⊥`: forces selecting exactly two lines (a second insertion).
example :
    let e0 : Fin 2 → ℚ := Pi.single 0 1
    let e1 : Fin 2 → ℚ := Pi.single 1 1
    let S : Fin 3 → Submodule ℚ (Fin 2 → ℚ) :=
      ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}, Submodule.span ℚ {e0 + e1}]
    ∃ J : Set (Fin 3), iSupIndep (fun j : J => S j) ∧
      IsCompl (⊥ : Submodule ℚ (Fin 2 → ℚ)) (⨆ j : J, S j) ∧
      ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ J = {i₁, i₂} := by
  let e0 : Fin 2 → ℚ := Pi.single 0 1
  let e1 : Fin 2 → ℚ := Pi.single 1 1
  let S : Fin 3 → Submodule ℚ (Fin 2 → ℚ) :=
    ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}, Submodule.span ℚ {e0 + e1}]
  have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
  have he1 : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
  have he01 : e0 + e1 ≠ 0 := fun h => by have := congrFun h 0; simp [e0, e1] at this
  have hsimple : ∀ i : Fin 3, IsSimpleModule ℚ (S i) := by
    intro i; fin_cases i
    · exact isSimple_span_singleton he0
    · exact isSimple_span_singleton he1
    · exact isSimple_span_singleton he01
  have hsum : (⨆ i : Fin 3, S i) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e0 + x 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact le_iSup S 0 (Submodule.subset_span (Set.mem_singleton e0))
    · exact le_iSup S 1 (Submodule.subset_span (Set.mem_singleton e1))
  obtain ⟨J, hJ_ind, hJ_compl⟩ :=
    exists_iSupIndep_isCompl ℚ ℚ (Fin 2 → ℚ) (Fin 3) S hsimple hsum ⊥
  have htop : (⨆ j : J, S j) = ⊤ := by
    simpa [codisjoint_iff] using hJ_compl.codisjoint
  have hnot_all : ¬ (0 ∈ J ∧ 1 ∈ J ∧ 2 ∈ J) := by
    rintro ⟨h0, h1, h2⟩
    have hdisj := iSupIndep_def.mp hJ_ind ⟨2, h2⟩
    have hmem : e0 + e1 ∈ S 2 ⊓ ⨆ (j : J) (_ : j ≠ ⟨2, h2⟩), S j := by
      refine ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
      refine Submodule.add_mem _ ?_ ?_
      · exact le_iSup₂ (f := fun (j : J) (_ : j ≠ ⟨2, h2⟩) => S j) ⟨0, h0⟩
          (fun h => absurd (congrArg Subtype.val h) (by dsimp; decide))
          (Submodule.subset_span (Set.mem_singleton e0))
      · exact le_iSup₂ (f := fun (j : J) (_ : j ≠ ⟨2, h2⟩) => S j) ⟨1, h1⟩
          (fun h => absurd (congrArg Subtype.val h) (by dsimp; decide))
          (Submodule.subset_span (Set.mem_singleton e1))
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact he01 hmem
  have hnot_sub_singleton : ∀ i : Fin 3, S i ≠ ⊤ := by
    intro i hi
    have h1 : Module.finrank ℚ (S i) = 1 := by
      fin_cases i
      · exact finrank_span_singleton he0
      · exact finrank_span_singleton he1
      · exact finrank_span_singleton he01
    rw [hi, finrank_top, Module.finrank_fin_fun] at h1
    omega
  refine ⟨J, hJ_ind, hJ_compl, ?_⟩
  by_cases h0 : (0 : Fin 3) ∈ J <;> by_cases h1 : (1 : Fin 3) ∈ J <;>
    by_cases h2 : (2 : Fin 3) ∈ J
  · exact absurd ⟨h0, h1, h2⟩ hnot_all
  · refine ⟨0, 1, by decide, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  · refine ⟨0, 2, by decide, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exfalso; apply hnot_sub_singleton 0
    rw [← htop]; refine le_antisymm (le_iSup (fun j : J => S j) ⟨0, h0⟩) (iSup_le fun j => ?_)
    have hj : j.val = 0 := by
      obtain ⟨v, hv⟩ := j; fin_cases v
      · rfl
      · exact absurd hv h1
      · exact absurd hv h2
    rw [hj]
  · refine ⟨1, 2, by decide, ?_⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exfalso; apply hnot_sub_singleton 1
    rw [← htop]; refine le_antisymm (le_iSup (fun j : J => S j) ⟨1, h1⟩) (iSup_le fun j => ?_)
    have hj : j.val = 1 := by
      obtain ⟨v, hv⟩ := j; fin_cases v
      · exact absurd hv h0
      · rfl
      · exact absurd hv h2
    rw [hj]
  · exfalso; apply hnot_sub_singleton 2
    rw [← htop]; refine le_antisymm (le_iSup (fun j : J => S j) ⟨2, h2⟩) (iSup_le fun j => ?_)
    have hj : j.val = 2 := by
      obtain ⟨v, hv⟩ := j; fin_cases v
      · exact absurd hv h0
      · exact absurd hv h1
      · rfl
    rw [hj]
  · exfalso
    have hbot : (⨆ j : J, S j) = ⊥ := by
      refine iSup_eq_bot.mpr fun j => ?_
      obtain ⟨v, hv⟩ := j; fin_cases v
      · exact absurd hv h0
      · exact absurd hv h1
      · exact absurd hv h2
    rw [htop] at hbot
    exact top_ne_bot hbot

-- Boundary case `W = ⊤`: the only complementing subfamily is empty.
example :
    let e0 : Fin 2 → ℚ := Pi.single 0 1
    let e1 : Fin 2 → ℚ := Pi.single 1 1
    let S : Fin 2 → Submodule ℚ (Fin 2 → ℚ) :=
      ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}]
    ∃ J : Set (Fin 2), J = ∅ ∧ iSupIndep (fun j : J => S j) ∧
      IsCompl (⊤ : Submodule ℚ (Fin 2 → ℚ)) (⨆ j : J, S j) := by
  let e0 : Fin 2 → ℚ := Pi.single 0 1
  let e1 : Fin 2 → ℚ := Pi.single 1 1
  let S : Fin 2 → Submodule ℚ (Fin 2 → ℚ) :=
    ![Submodule.span ℚ {e0}, Submodule.span ℚ {e1}]
  have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
  have he1 : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
  have hsimple : ∀ i : Fin 2, IsSimpleModule ℚ (S i) := by
    intro i; fin_cases i
    · exact isSimple_span_singleton he0
    · exact isSimple_span_singleton he1
  have hsum : (⨆ i : Fin 2, S i) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e0 + x 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact le_iSup S 0 (Submodule.subset_span (Set.mem_singleton e0))
    · exact le_iSup S 1 (Submodule.subset_span (Set.mem_singleton e1))
  obtain ⟨J, hJ_ind, hJ_compl⟩ :=
    exists_iSupIndep_isCompl ℚ ℚ (Fin 2 → ℚ) (Fin 2) S hsimple hsum ⊤
  refine ⟨J, ?_, hJ_ind, hJ_compl⟩
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  fin_cases i
  · have hmem : e0 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) ⊓ ⨆ j : J, S j :=
      ⟨trivial, le_iSup (fun j : J => S j) ⟨0, hi⟩
        (Submodule.subset_span (Set.mem_singleton e0))⟩
    rw [disjoint_iff.mp hJ_compl.disjoint, Submodule.mem_bot] at hmem
    exact he0 hmem
  · have hmem : e1 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) ⊓ ⨆ j : J, S j :=
      ⟨trivial, le_iSup (fun j : J => S j) ⟨1, hi⟩
        (Submodule.subset_span (Set.mem_singleton e1))⟩
    rw [disjoint_iff.mp hJ_compl.disjoint, Submodule.mem_bot] at hmem
    exact he1 hmem

-- Degenerate case `V = 0` with empty index type `I = Fin 0`.
example :
    ∃ J : Set (Fin 0),
      iSupIndep (fun j : J => (Fin.elim0 j.val : Submodule ℚ (Fin 0 → ℚ))) ∧
      IsCompl (⊥ : Submodule ℚ (Fin 0 → ℚ))
        (⨆ j : J, (Fin.elim0 j.val : Submodule ℚ (Fin 0 → ℚ))) :=
  exists_iSupIndep_isCompl ℚ ℚ (Fin 0 → ℚ) (Fin 0) Fin.elim0
    (fun i => Fin.elim0 i) (Subsingleton.elim _ _) ⊥

end MathlibExtTest.Algebra.SimpleSubmoduleComplement
