/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.MultilayerPageRankMulticensConvergence

/-!
# Tests for MultiCens convergence

A network with two genes and two layers has weight `1 / 8` on every edge,
split into within-layer and between-layer matrices. With damping `1 / 2`,
these tests verify the hand-calculated values, uniqueness among fixed points,
and convergence from every starting vector for all seven centralities.
The empty query set and zero damping are also covered.
-/

noncomputable section

open WantedExt.Biology.MultilayerPageRankWanted
open scoped Topology Matrix ENNReal Matrix.Norms.Operator

private abbrev Node := Fin 2 × Fin 2
private abbrev Vec := Node → ℝ

private def within : Matrix Node Node ℝ := fun x y => if x.2 = y.2 then 1 / 8 else 0
private def between : Matrix Node Node ℝ := fun x y => if x.2 = y.2 then 0 else 1 / 8

private lemma within_nonneg : ∀ x y, 0 ≤ within x y := by
  intro x y
  unfold within
  split_ifs <;> norm_num

private lemma between_nonneg : ∀ x y, 0 ≤ between x y := by
  intro x y
  unfold between
  split_ifs <;> norm_num

private lemma within_block : ∀ x y, x.2 ≠ y.2 → within x y = 0 := by
  intro x y h
  simp [within, h]

private lemma between_block : ∀ x y, x.2 = y.2 → between x y = 0 := by
  intro x y h
  simp [between, h]

private lemma radius_bound : matrixSpectralRadius (within + between) ≤ 1 := by
  let Z : Matrix Node Node ℂ := fun _ _ => 1 / 8
  have heq : (within + between).map (algebraMap ℝ ℂ) = Z := by
    ext x y
    by_cases h : x.2 = y.2 <;> simp [within, between, h, Z]
  unfold matrixSpectralRadius
  rw [heq]
  refine (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans ?_
  have hn : ‖Z‖₊ ≤ 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro x _
    norm_num [Z, Fintype.sum_prod_type, Fin.sum_univ_two, nnNorm_div]
  rw [eNorm_eq_nnNorm]
  exact_mod_cast hn


private def versatilityStep (y : Vec) : Vec :=
  (1 / 2 : ℝ) • ((within + between) *ᵥ y) + (1 / 8 : ℝ) • allOnesVec 2 2

private def localStep (y : Vec) : Vec :=
  (1 / 2 : ℝ) • (within *ᵥ y) + (1 / 4 : ℝ) • allOnesVec 2 2

private def layerStep (i : Fin 2) (y : Vec) : Vec :=
  (1 / 2 : ℝ) • ((colBlockZero 2 2 within i) *ᵥ y) +
    (1 / 4 : ℝ) • layerIndicator 2 2 i

private def globalStep (l y : Vec) : Vec :=
  (1 / 2 : ℝ) • (((within + between) *ᵥ y) + (between *ᵥ l)) +
    (1 / 8 : ℝ) • allOnesVec 2 2

private def layerGlobalStep (i : Fin 2) (li y : Vec) : Vec :=
  (1 / 2 : ℝ) • (((within + between) *ᵥ y) + (between *ᵥ li)) +
    (1 / 8 : ℝ) • layerIndicator 2 2 i

private def localSetStep (i : Fin 2) (Q : Finset (Fin 2)) (y : Vec) : Vec :=
  (1 / 2 : ℝ) • ((colBlockZero 2 2 within i) *ᵥ y) +
    (1 / 4 : ℝ) • queryIndicator 2 2 i Q

private def queryStep (i : Fin 2) (Q : Finset (Fin 2)) (s y : Vec) : Vec :=
  (1 / 2 : ℝ) • (((within + between) *ᵥ y) + (between *ᵥ s)) +
    (1 / 8 : ℝ) • queryIndicator 2 2 i Q


private def Converges (f : Vec → Vec) : Prop :=
  ∃! x, x = f x ∧ ∀ y0,
    Filter.Tendsto (fun k : ℕ => f^[k] y0) Filter.atTop (𝓝 x)

private lemma network_convergence :
    Converges versatilityStep ∧ Converges localStep ∧
    (∀ i, Converges (layerStep i)) ∧
    (∀ l, l = localStep l → Converges (globalStep l)) ∧
    (∀ i li, li = layerStep i li → Converges (layerGlobalStep i li)) ∧
    (∀ i Q, Converges (localSetStep i Q)) ∧
    (∀ i Q s, s = localSetStep i Q s → Converges (queryStep i Q s)) := by
  unfold Converges versatilityStep localStep layerStep globalStep layerGlobalStep
    localSetStep queryStep
  convert multicens_convergence 2 2 (by norm_num) (by norm_num)
    within between within_nonneg between_nonneg within_block between_block radius_bound
    (1 / 2) (by norm_num) (by norm_num) using 1 <;> norm_num

private def StableAt (f : Vec → Vec) (x : Vec) : Prop :=
  x = f x ∧ (∀ y, y = f y → y = x) ∧
    ∀ y0, Filter.Tendsto (fun k : ℕ => f^[k] y0) Filter.atTop (𝓝 x)

private lemma stable_at (f : Vec → Vec)
    (h : ∃! x, x = f x ∧ ∀ y0,
      Filter.Tendsto (fun k : ℕ => f^[k] y0) Filter.atTop (𝓝 x))
    (x : Vec) (hx : x = f x) : StableAt f x := by
  obtain ⟨z, hz, _⟩ := h
  have heq (y : Vec) (hy : y = f y) : y = z := by
    have hi : ∀ k : ℕ, f^[k] y = y := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, ← hy]
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [hi] using hz.2 y)
  have hxz := heq x hx
  exact ⟨hx, fun y hy => (heq y hy).trans hxz.symm, by simpa only [hxz] using hz.2⟩


-- Versatility differs from local centrality because there are four supra-nodes.
private lemma versatility_value : StableAt versatilityStep (fun _ => 1 / 6) := by
  apply stable_at
  · exact network_convergence.1
  · ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;>
      norm_num [versatilityStep, within, between, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, allOnesVec]

private lemma local_value : StableAt localStep (fun _ => 2 / 7) := by
  apply stable_at
  · exact network_convergence.2.1
  · ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;>
      norm_num [localStep, within, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, allOnesVec]

private lemma layer_value (i : Fin 2) :
    StableAt (layerStep i) (fun x => if x.2 = i then 2 / 7 else 0) := by
  apply stable_at
  · exact network_convergence.2.2.1 i
  · ext ⟨g, j⟩
    fin_cases i <;> fin_cases g <;> fin_cases j <;>
      norm_num [layerStep, within, colBlockZero, layerIndicator, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]

-- Between-layer input makes the global centrality strictly larger than versatility.
example : StableAt (globalStep (fun _ => 2 / 7)) (fun _ => 3 / 14) := by
  apply stable_at
  · exact network_convergence.2.2.2.1 _ local_value.1
  · ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;>
      norm_num [globalStep, within, between, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, allOnesVec]

example (i : Fin 2) :
    StableAt (layerGlobalStep i (fun x => if x.2 = i then 2 / 7 else 0))
      (fun x => if x.2 = i then 17 / 112 else 1 / 16) := by
  apply stable_at
  · exact network_convergence.2.2.2.2.1 i _ (layer_value i).1
  · ext ⟨g, j⟩
    fin_cases i <;> fin_cases g <;> fin_cases j <;>
      norm_num [layerGlobalStep, within, between, layerIndicator, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]

private def localSetValue (x : Node) : ℝ :=
  if x.2 = 1 then (if x.1 = 0 then 15 / 56 else 1 / 56) else 0

private lemma local_set_value : StableAt (localSetStep 1 {0}) localSetValue := by
  apply stable_at
  · exact network_convergence.2.2.2.2.2.1 1 {0}
  · ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;>
      norm_num [localSetStep, localSetValue, within, colBlockZero, queryIndicator,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

-- The query centrality propagates to the other layer as well as the other gene.
example : StableAt (queryStep 1 {0} localSetValue)
    (fun x => if x.2 = 1 then (if x.1 = 0 then 31 / 224 else 3 / 224) else 1 / 32) := by
  apply stable_at
  · exact network_convergence.2.2.2.2.2.2 1 {0} _ local_set_value.1
  · ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;>
      norm_num [queryStep, localSetValue, within, between, queryIndicator,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma empty_local_set (i : Fin 2) : StableAt (localSetStep i ∅) 0 := by
  apply stable_at
  · exact network_convergence.2.2.2.2.2.1 i ∅
  · ext x
    simp [localSetStep, queryIndicator]

example (i : Fin 2) : StableAt (queryStep i ∅ 0) 0 := by
  apply stable_at
  · exact network_convergence.2.2.2.2.2.2 i ∅ 0 (empty_local_set i).1
  · ext x
    simp [queryStep, queryIndicator]

-- Zero damping still has a unique limit from every initial vector.
example : StableAt (fun _ => (1 / 4 : ℝ) • allOnesVec 2 2)
    ((1 / 4 : ℝ) • allOnesVec 2 2) := by
  apply stable_at
  · have h := multicens_convergence 2 2 (by norm_num) (by norm_num)
      within between within_nonneg between_nonneg within_block between_block radius_bound
      0 (by norm_num) (by norm_num)
    simpa using h.1
  · rfl
