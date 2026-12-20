/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.CuttingPlanes
import Mathlib.Tactic.Linarith

/-!
# Tests for Cutting Planes and facelike Stabbing Planes
-/

namespace MathlibExtTest.Logic.CuttingPlanes

open MathlibExt.Logic.StabbingPlanesProofSystemWanted
open MathlibExt.Logic.CuttingPlanes

/-- Degenerate `n = 0`: `F = {(0, 3)}` is refuted in 2 Cutting Planes lines via division by `3`. -/
example :
    IsCuttingPlanesRefutation (n := 0) ({((0 : Fin 0 → ℤ), (3 : ℤ))} : Finset _)
      [(0, 3), (0, 1)] := by
  refine ⟨fun k hk => ?_, rfl⟩
  match k, hk with
  | 0, _ => exact Or.inl (by simp)
  | 1, _ =>
    right; right; right
    exact ⟨(0, 3), by simp, 3, by decide, fun i => Fin.elim0 i, by norm_num, by norm_num⟩
  | k + 2, hk => simp at hk

/-- Degenerate `n = 0`: `F = {(0, 3)}` is refuted by a single-leaf facelike SP tree of size `1`. -/
example :
    let F : Finset ((Fin 0 → ℤ) × ℤ) := {(0, 3)}
    IsFacelikeSPRefutation 0 F (SPTree.leaf F) ∧
      (stabbing_planes_refutation 0 F).1.2.1 (SPTree.leaf F) = 1 := by
  intro F
  refine ⟨⟨?_, trivial⟩, rfl⟩
  obtain ⟨Aux, hleaf, _, hP⟩ := (stabbing_planes_refutation 0 F).2.1
  rw [hP]
  refine ⟨rfl, (hleaf F).mpr ?_⟩
  refine ⟨Fin.elim0, Fin.elim0, fun _ => 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun _ => by norm_num, fun i => Fin.elim0 i, ?_⟩
  simp [F]

/-- Degenerate `F = ∅` for `n = 0` and `n = 2` admits neither a CP nor a facelike SP refutation. -/
example (π : List ((Fin 0 → ℤ) × ℤ)) : ¬ IsCuttingPlanesRefutation (∅ : Finset _) π :=
  not_isCuttingPlanesRefutation_of_int (x := Fin.elim0) (fun i => Fin.elim0 i) (by simp)

example (T : SPTree 0) : ¬ IsFacelikeSPRefutation 0 (∅ : Finset _) T :=
  not_isFacelikeSPRefutation_of_int (x := Fin.elim0) (fun i => Fin.elim0 i) (by simp)

example (π : List ((Fin 2 → ℤ) × ℤ)) : ¬ IsCuttingPlanesRefutation (∅ : Finset _) π :=
  not_isCuttingPlanesRefutation_of_int (x := fun _ => 0) (fun _ => by omega) (by simp)

example (T : SPTree 2) : ¬ IsFacelikeSPRefutation 2 (∅ : Finset _) T :=
  not_isFacelikeSPRefutation_of_int (x := fun _ => 0) (fun _ => by omega) (by simp)

/-- Nontrivial `n = 1` system `2 x₀ ≥ 1, -2 x₀ ≥ -1` (real solution `x₀ = 1/2`, no integer
solution): explicit 5-line CP refutation exercising division with both positive and negative
right-hand sides. -/
example :
    let F : Finset ((Fin 1 → ℤ) × ℤ) := {(![2], 1), (![-2], -1)}
    let π : List ((Fin 1 → ℤ) × ℤ) :=
      [(![2], 1), (![1], 1), (![-2], -1), (![-1], 0), (0, 1)]
    IsCuttingPlanesRefutation F π := by
  intro F π
  refine ⟨fun k hk => ?_, rfl⟩
  match k, hk with
  | 0, _ => exact Or.inl (by simp [F, π])
  | 1, _ =>
    right; right; right
    exact ⟨(![2], 1), by simp [π], 2, by decide, fun i => by fin_cases i; rfl,
      by dsimp [π]; omega, by dsimp [π]; omega⟩
  | 2, _ => exact Or.inl (by simp [F, π])
  | 3, _ =>
    right; right; right
    exact ⟨(![-2], -1), by simp [π], 2, by decide, fun i => by fin_cases i; rfl,
      by dsimp [π]; omega, by dsimp [π]; omega⟩
  | 4, _ =>
    right; right; left
    refine ⟨(![1], 1), by simp [π], (![-1], 0), by simp [π], 1, 1, ?_⟩
    ext i
    · fin_cases i; rfl
    · rfl
  | k + 5, hk => simp [π] at hk

/-- The same `n = 1` system `2 x₀ ≥ 1, -2 x₀ ≥ -1` has a 3-node facelike SP refutation
branching on `x₀ ≤ 0` vs `x₀ ≥ 1`. -/
example :
    let F : Finset ((Fin 1 → ℤ) × ℤ) := {(![2], 1), (![-2], -1)}
    let L : SPTree 1 := SPTree.leaf (Insert.insert (![1], 1) F)
    let R : SPTree 1 := SPTree.leaf (Insert.insert (-![1], 0) F)
    let T : SPTree 1 := SPTree.node F ![1] 1 L R
    IsFacelikeSPRefutation 1 F T ∧ (stabbing_planes_refutation 1 F).1.2.1 T = 3 := by
  intro F L R T
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · obtain ⟨Aux, hleaf, hnode, hP⟩ := (stabbing_planes_refutation 1 F).2.1
    rw [hP]
    refine ⟨rfl, (hnode F ![1] 1 L R).mpr ⟨rfl, rfl, ?_, ?_⟩⟩
    · rw [hleaf]
      let w : ((Fin 1 → ℤ) × ℤ) → ℝ :=
        fun p => if p = (![1], 1) then 2 else if p = (![-2], -1) then 1 else 0
      refine ⟨fun _ => 0, fun _ => 0, fun s => w s.val,
        fun _ => le_rfl, fun _ => le_rfl,
        fun s => by dsimp only [w]; split_ifs <;> norm_num, ?_, ?_⟩
      · intro i; fin_cases i
        change 0 - 0 + ∑ s ∈ (Insert.insert (![1], 1) F).attach, w s.val * (s.val.1 0 : ℝ) = 0
        rw [Finset.sum_attach (f := fun p => w p * (p.1 0 : ℝ))]
        have h1 : ((![1], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![2], 1) := by decide
        have h2 : ((![1], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        have h3 : ((![2], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        simp only [F, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h1, h2, h3, or_self, not_false_eq_true, Finset.sum_singleton, w, ↓reduceIte,
          h1.symm, h2.symm]
        norm_num
      · change -(∑ _ : Fin 1, (0 : ℝ)) +
            ∑ s ∈ (Insert.insert (![1], 1) F).attach, w s.val * (s.val.2 : ℝ) ≥ 1
        rw [Finset.sum_attach (f := fun p => w p * (p.2 : ℝ))]
        have h1 : ((![1], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![2], 1) := by decide
        have h2 : ((![1], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        have h3 : ((![2], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        simp only [F, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h1, h2, h3, or_self, not_false_eq_true, Finset.sum_singleton, w, ↓reduceIte,
          h1.symm, h2.symm]
        norm_num
    · rw [hleaf]
      let w : ((Fin 1 → ℤ) × ℤ) → ℝ :=
        fun p => if p = (-![1], 0) then 2 else if p = (![2], 1) then 1 else 0
      refine ⟨fun _ => 0, fun _ => 0, fun s => w s.val,
        fun _ => le_rfl, fun _ => le_rfl,
        fun s => by dsimp only [w]; split_ifs <;> norm_num, ?_, ?_⟩
      · intro i; fin_cases i
        change 0 - 0 + ∑ s ∈ (Insert.insert (-![1], 0) F).attach, w s.val * (s.val.1 0 : ℝ) = 0
        rw [Finset.sum_attach (f := fun p => w p * (p.1 0 : ℝ))]
        have h1 : ((-![1], 0) : (Fin 1 → ℤ) × ℤ) ≠ (![2], 1) := by decide
        have h2 : ((-![1], 0) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        have h3 : ((![2], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        simp only [F, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h1, h2, h3, or_self, not_false_eq_true, Finset.sum_singleton, w, ↓reduceIte,
          h1.symm, h2.symm]
        norm_num
      · change -(∑ _ : Fin 1, (0 : ℝ)) +
            ∑ s ∈ (Insert.insert (-![1], 0) F).attach, w s.val * (s.val.2 : ℝ) ≥ 1
        rw [Finset.sum_attach (f := fun p => w p * (p.2 : ℝ))]
        have h1 : ((-![1], 0) : (Fin 1 → ℤ) × ℤ) ≠ (![2], 1) := by decide
        have h2 : ((-![1], 0) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        have h3 : ((![2], 1) : (Fin 1 → ℤ) × ℤ) ≠ (![-2], -1) := by decide
        simp only [F, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h1, h2, h3, or_self, not_false_eq_true, Finset.sum_singleton, w, ↓reduceIte,
          h1.symm, h2.symm]
        norm_num
  · refine ⟨Or.inl ?_, trivial, trivial⟩
    intro ⟨x, hxF, hxle⟩
    exfalso
    have hge := hxF.2 ⟨(![2], 1), by simp [F]⟩
    simp [evalLine, dotProduct] at hge hxle
    linarith

/-- Truly facelike (non-pathlike) query on `[0, 1]^2`: both sides of `(x₀ ≤ 0, x₀ ≥ 1)` are
nonempty, yet the query is facelike because `P ∩ {x₀ ≤ 0}` is the face exposed by `x ↦ -x₀`. -/
example :
    let P : Set (Fin 2 → ℝ) := {x | polytopeOf (∅ : Finset _) x}
    (P ∩ {x | evalLine ![1, 0] x ≤ ((1 - 1 : ℤ) : ℝ)}).Nonempty ∧
    (P ∩ {x | evalLine ![1, 0] x ≥ ((1 : ℤ) : ℝ)}).Nonempty ∧
    IsFacelikeQuery P ![1, 0] 1 := by
  intro P
  have empty_mem : ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → x ∈ P := fun x hx =>
    ⟨hx, fun s => (Finset.notMem_empty s.1 s.2).elim⟩
  refine ⟨⟨![0, 0], empty_mem ![0, 0] (fun i => by fin_cases i <;> norm_num), ?_⟩,
    ⟨![1, 0], empty_mem ![1, 0] (fun i => by fin_cases i <;> norm_num), ?_⟩, Or.inl ?_⟩
  · simp [evalLine, dotProduct]
  · simp [evalLine, dotProduct]
  · intro _
    let l : StrongDual ℝ (Fin 2 → ℝ) :=
      ⟨-LinearMap.proj (R := ℝ) (0 : Fin 2), (continuous_apply (0 : Fin 2)).neg⟩
    have hl : ∀ z : Fin 2 → ℝ, l z = -z 0 := fun _ => rfl
    refine ⟨l, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hl, neg_le_neg_iff]
    constructor
    · rintro ⟨hxP, hxle⟩
      refine ⟨hxP, fun y hyP => ?_⟩
      simp [evalLine, dotProduct] at hxle
      have hx0 : 0 ≤ x 0 := (hxP.1 0).1
      have hy0 : 0 ≤ y 0 := (hyP.1 0).1
      linarith
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, ?_⟩
      have h0 : (![0, 0] : Fin 2 → ℝ) ∈ P :=
        empty_mem ![0, 0] (fun i => by fin_cases i <;> norm_num)
      have hle := hmax ![0, 0] h0
      simp [evalLine, dotProduct] at hle ⊢
      linarith

/-- Non-facelike query on `[0, 1]^2`: `(2 x₀ + 2 x₁ ≤ 1, 2 x₀ + 2 x₁ ≥ 2)` cuts `[0, 1]^2` into
two nonempty non-faces. -/
example :
    ¬ IsFacelikeQuery {x : Fin 2 → ℝ | polytopeOf (∅ : Finset _) x} ![2, 2] 2 := by
  set P : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | polytopeOf (∅ : Finset _) x}
  have memP : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (![a, b] : Fin 2 → ℝ) ∈ P := by
    intro a b ha0 ha1 hb0 hb1
    exact ⟨fun i => by fin_cases i <;> simp [ha0, ha1, hb0, hb1],
      fun s => (Finset.notMem_empty s.1 s.2).elim⟩
  rintro (hL | hR)
  · have hne : (P ∩ {x | evalLine ![2, 2] x ≤ ((2 - 1 : ℤ) : ℝ)}).Nonempty := by
      refine ⟨![0, 0], memP 0 0 le_rfl (by norm_num) le_rfl (by norm_num), ?_⟩
      simp [evalLine, dotProduct]
    obtain ⟨l, hl⟩ := hL hne
    have h0 : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
      rw [← hl]
      exact ⟨memP 0 0 le_rfl (by norm_num) le_rfl (by norm_num), by simp [evalLine, dotProduct]⟩
    have hhalf : (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
      rw [← hl]
      refine ⟨memP (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num), ?_⟩
      simp [evalLine, dotProduct]
    have hl0 : l ![0, 0] = 0 := by
      have : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
      rw [this, map_zero]
    have hlhalf : l ![(1 / 2 : ℝ), 0] = 0 := by
      have h1 := h0.2 ![(1 / 2 : ℝ), 0] hhalf.1
      have h2 := hhalf.2 ![0, 0] h0.1
      linarith
    have hl10 : l ![1, 0] = 0 := by
      have hvec : (![1, 0] : Fin 2 → ℝ) = (2 : ℝ) • ![(1 / 2 : ℝ), 0] := by
        ext i; fin_cases i <;> norm_num
      rw [hvec, map_smul, hlhalf, smul_zero]
    have h10_mem : (![1, 0] : Fin 2 → ℝ) ∈ P ∩ {x | evalLine ![2, 2] x ≤ ((2 - 1 : ℤ) : ℝ)} := by
      rw [hl]
      refine ⟨memP 1 0 (by norm_num) le_rfl le_rfl (by norm_num), fun y hy => ?_⟩
      rw [hl10, ← hl0]
      exact h0.2 y hy
    have hbad := h10_mem.2
    simp [evalLine, dotProduct] at hbad
  · have hne : (P ∩ {x | evalLine ![2, 2] x ≥ ((2 : ℤ) : ℝ)}).Nonempty := by
      refine ⟨![1, 1], memP 1 1 (by norm_num) le_rfl (by norm_num) le_rfl, ?_⟩
      simp [evalLine, dotProduct]
    obtain ⟨l, hl⟩ := hR hne
    have h11 : (![1, 1] : Fin 2 → ℝ) ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
      rw [← hl]
      refine ⟨memP 1 1 (by norm_num) le_rfl (by norm_num) le_rfl, ?_⟩
      simp [evalLine, dotProduct]
    have h10 : (![1, 0] : Fin 2 → ℝ) ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
      rw [← hl]
      refine ⟨memP 1 0 (by norm_num) le_rfl le_rfl (by norm_num), ?_⟩
      simp [evalLine, dotProduct]
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
      rw [← hl]
      refine ⟨memP 0 1 le_rfl (by norm_num) (by norm_num) le_rfl, ?_⟩
      simp [evalLine, dotProduct]
    have heq1 : l ![1, 0] = l ![1, 1] := le_antisymm (h11.2 _ h10.1) (h10.2 _ h11.1)
    have heq2 : l ![0, 1] = l ![1, 1] := le_antisymm (h11.2 _ h01.1) (h01.2 _ h11.1)
    have hadd : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by
      ext i; fin_cases i <;> norm_num
    have hl11 : l ![1, 1] = 0 := by
      have := congrArg l hadd
      rw [map_add, heq1, heq2] at this
      linarith
    have hl0 : l ![0, 0] = 0 := by
      have : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
      rw [this, map_zero]
    have h00_mem : (![0, 0] : Fin 2 → ℝ) ∈ P ∩ {x | evalLine ![2, 2] x ≥ ((2 : ℤ) : ℝ)} := by
      rw [hl]
      refine ⟨memP 0 0 le_rfl (by norm_num) le_rfl (by norm_num), fun y hy => ?_⟩
      rw [hl0, ← hl11]
      exact h11.2 y hy
    have hbad := h00_mem.2
    simp [evalLine, dotProduct] at hbad
    linarith

#print axioms IsCuttingPlanesDerivation.eval_ge_of_int
#print axioms not_isCuttingPlanesRefutation_of_int
#print axioms not_spRefutation_of_int
#print axioms not_isFacelikeSPRefutation_of_int

end MathlibExtTest.Logic.CuttingPlanes
