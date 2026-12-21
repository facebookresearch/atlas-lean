/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# Ulam discretization of the transfer operator

Partition `[0,1]` into equal cells and record the fractions sent from each cell to each
other cell. The resulting row-stochastic matrix acts on row vectors of cell masses. For
a nonsingular map this is precisely the action of the Perron–Frobenius operator on step
densities followed by averaging on the partition. A stationary probability row vector
therefore yields a density fixed by the averaged operator, not necessarily by the original
operator.

## References

* S. M. Ulam, *A Collection of Mathematical Problems*, Interscience, 1960.
* T.-Y. Li, *Finite approximation for the Frobenius-Perron operator. A solution to Ulam's
  conjecture*, J. Approx. Theory 17 (1976), 177–186,
  <https://doi.org/10.1016/0021-9045(76)90037-X>. The results here concern the finite
  discretization, not convergence as the mesh is refined.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped BigOperators Matrix NNReal ENNReal

namespace MathlibExt.Dynamics.UlamDiscretization

/-- Lebesgue measure restricted to the closed unit interval. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

local instance : IsFiniteMeasure unitMeasure := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- The `i`th of `n+1` equal cells. Every cell is left-closed and right-open, except the last
which also contains `1`. Thus each point of `[0,1]` belongs to exactly one cell. -/
noncomputable def cell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  if i.val = n then Icc (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ))
  else Ico (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ))

/-- Every cell is Borel measurable. -/
theorem measurableSet_cell (n : ℕ) (i : Fin (n + 1)) : MeasurableSet (cell n i) := by
  unfold cell
  split <;> first | exact measurableSet_Icc | exact measurableSet_Ico

private theorem mesh_pos (n : ℕ) : 0 < (n + 1 : ℝ) := by positivity

private theorem cell_subset (n : ℕ) (i : Fin (n + 1)) : cell n i ⊆ Icc (0 : ℝ) 1 := by
  have hlo : (0 : ℝ) ≤ i.val / (n + 1 : ℝ) := by positivity
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hhi : (i.val + 1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (mesh_pos n)).2
    have : (i.val : ℝ) ≤ n := by exact_mod_cast hi
    linarith
  intro x hx
  unfold cell at hx
  split at hx
  · exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  · exact ⟨hlo.trans hx.1, hx.2.le.trans hhi⟩

private theorem meshCell_subset_cell (n : ℕ) (i : Fin (n + 1)) :
    Ico (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ)) ⊆ cell n i := by
  unfold cell
  split
  · exact Ico_subset_Icc_self
  · exact subset_rfl

private theorem one_mem_last (n : ℕ) : (1 : ℝ) ∈ cell n (Fin.last n) := by
  have hn : (n + 1 : ℝ) ≠ 0 := (mesh_pos n).ne'
  have hle : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_iff₀ (mesh_pos n)).2 (by linarith)
  simp [cell, hn, hle]

/-- The cells cover exactly the closed unit interval. -/
theorem iUnion_cell (n : ℕ) : (⋃ i : Fin (n + 1), cell n i) = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun i => cell_subset n i) ?_
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hx' | rfl
  · let z : ℕ → ℝ := fun j => (j : ℝ) / (n + 1 : ℝ)
    have h₀ : z 0 = 0 := by simp [z]
    have h₁ : z (n + 1) = 1 := by simp [z, (mesh_pos n).ne']
    have hm : x ∈ Ico (z 0) (z (n + 1)) := by rw [h₀, h₁]; exact ⟨hx.1, hx'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (Ico_subset_biUnion_Ico (n + 1) z hm)
    obtain ⟨hj₀, hj₁⟩ := mem_iUnion.mp hj
    let i : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj₀⟩
    have hc : x ∈ Ico (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ)) := by
      simpa only [z, i, Nat.cast_add, Nat.cast_one] using hj₁
    exact mem_iUnion.mpr ⟨i, meshCell_subset_cell n i hc⟩
  · exact mem_iUnion.mpr ⟨Fin.last n, one_mem_last n⟩

private theorem cell_disjoint_of_lt (n : ℕ) {i j : Fin (n + 1)} (h : i < j) :
    Disjoint (cell n i) (cell n j) := by
  have hij : i.val + 1 ≤ j.val := h
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hi : i.val ≠ n := by omega
  have hij' : (i.val + 1 : ℝ) / (n + 1 : ℝ) ≤ j.val / (n + 1 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (mesh_pos n).le
    exact_mod_cast hij
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' : x < (i.val + 1 : ℝ) / (n + 1 : ℝ) := by
    have hx₀ : x ∈ Ico (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ)) := by
      simpa only [cell, ite_eq_right hi] using hx
    exact hx₀.2
  have hy' : (j.val : ℝ) / (n + 1 : ℝ) ≤ x := by
    unfold cell at hy
    split at hy <;> exact hy.1
  exact hx'.not_ge (hij'.trans hy')

/-- Distinct cells have empty intersection, including at their endpoints. -/
theorem pairwiseDisjoint_cell (n : ℕ) : Pairwise (Disjoint on cell n) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact cell_disjoint_of_lt n h
  · exact (cell_disjoint_of_lt n h).symm

/-- Each cell has Lebesgue mass `1/(n+1)`; closing the last cell does not change its mass. -/
theorem unitMeasure_real_cell (n : ℕ) (i : Fin (n + 1)) :
    unitMeasure.real (cell n i) = 1 / (n + 1 : ℝ) := by
  rw [unitMeasure, measureReal_restrict_apply (measurableSet_cell n i),
    inter_eq_left.mpr (cell_subset n i)]
  have hi : (i.val : ℝ) / (n + 1 : ℝ) ≤ (i.val + 1 : ℝ) / (n + 1 : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) (mesh_pos n).le
  have he : (i.val + 1 : ℝ) / (n + 1 : ℝ) - i.val / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by
    rw [← sub_div, add_sub_cancel_left]
  unfold cell
  split
  · rw [Real.volume_real_Icc_of_le hi, he]
  · rw [Real.volume_real_Ico_of_le hi, he]

/-- `transitionMatrix n T i j` is `(n+1)` times the Lebesgue mass of the part of cell `i`
that `T` maps into cell `j`. Rows are source cells and columns are destination cells. -/
noncomputable def transitionMatrix (n : ℕ) (T : ℝ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (n + 1 : ℝ) * unitMeasure.real (cell n i ∩ T ⁻¹' cell n j)

/-- If `T` is a measurable self-map of `[0,1]`, its discretization is row-stochastic.
Nonsingularity and preservation of Lebesgue measure are not needed for this result. -/
theorem transitionMatrix_mem_rowStochastic (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hmap : MapsTo T (Icc 0 1) (Icc 0 1)) :
    transitionMatrix n T ∈ Matrix.rowStochastic ℝ (Fin (n + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => mul_nonneg (mesh_pos n).le ENNReal.toReal_nonneg, fun i => ?_⟩
  let s : Fin (n + 1) → Set ℝ := fun j => cell n i ∩ T ⁻¹' cell n j
  have hs : Pairwise (Disjoint on s) := by
    intro j k hjk
    change Disjoint (s j) (s k)
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp (pairwiseDisjoint_cell n hjk) hx.2 hy.2
  have hu : (⋃ j, s j) = cell n i := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have hy := hmap (cell_subset n i hx)
    rw [← iUnion_cell n] at hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  have hms : ∀ j, MeasurableSet (s j) :=
    fun j => (measurableSet_cell n i).inter (hT (measurableSet_cell n j))
  change (∑ j, (n + 1 : ℝ) * unitMeasure.real (s j)) = 1
  rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hs hms, hu, unitMeasure_real_cell]
  exact mul_div_cancel₀ 1 (mesh_pos n).ne'

/-- The step density representing row masses `v`: its value on cell `i` is `(n+1) * v i`.
It is zero outside the unit interval. -/
noncomputable def stepDensity (n : ℕ) (v : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (cell n i).indicator (fun _ => (n + 1 : ℝ) * v i) x

/-- Integrate a function on each cell to obtain its row vector of cell masses. -/
noncomputable def cellMasses (n : ℕ) (f : ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∫ x in cell n i, f x ∂unitMeasure

/-- Average an integrable density on the finite partition. On each cell this gives its integral
on that cell divided by the cell's mass. Outside this domain the set integral defaults to zero
on any cell on which the function is not integrable. -/
noncomputable def cellAverage (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  stepDensity n (cellMasses n f)

private theorem integral_stepDensity_on (n : ℕ) (v : Fin (n + 1) → ℝ) (s : Set ℝ) :
    (∫ x in s, stepDensity n v x ∂unitMeasure) =
      ∑ i, (n + 1 : ℝ) * v i * unitMeasure.real (s ∩ cell n i) := by
  unfold stepDensity
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_indicator (measurableSet_cell n i), setIntegral_const, smul_eq_mul, mul_comm]
  · intro i _
    exact ((integrable_const ((n + 1 : ℝ) * v i)).indicator (measurableSet_cell n i)).integrableOn

/-- The step density constructed from `v` has exactly the masses `v`. -/
theorem cellMasses_stepDensity (n : ℕ) (v : Fin (n + 1) → ℝ) :
    cellMasses n (stepDensity n v) = v := by
  funext j
  rw [cellMasses, integral_stepDensity_on]
  rw [Finset.sum_eq_single j]
  · rw [inter_self, unitMeasure_real_cell]
    field_simp [(mesh_pos n).ne']
  · intro i _ hi
    rw [Set.disjoint_iff_inter_eq_empty.mp (pairwiseDisjoint_cell n hi.symm)]
    simp
  · simp

/-- Push each cell-restricted measure forward and multiply its Radon–Nikodym density by
`(n+1) * v i`, then sum. For a nonsingular map this is the transfer of `stepDensity n v`.
No nonsingularity is imposed by the definition itself: for a singular pushforward the
Radon–Nikodym derivative does not recover its singular part. -/
noncomputable def transferStep (n : ℕ) (T : ℝ → ℝ) (v : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (n + 1 : ℝ) * v i * (((unitMeasure.restrict (cell n i)).map T).rnDeriv unitMeasure x).toReal

/-- For a measurable nonsingular map the transferred step density is integrable and satisfies
Perron–Frobenius duality: its integral on a measurable set is the input integral on the
preimage of that set. Nonsingularity is expressed by absolute continuity of the pushed measure. -/
theorem transferStep_integrable_and_duality (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hns : unitMeasure.map T ≪ unitMeasure) (v : Fin (n + 1) → ℝ) :
    Integrable (transferStep n T v) unitMeasure ∧
      ∀ s : Set ℝ, MeasurableSet s →
        (∫ x in s, transferStep n T v x ∂unitMeasure) =
          ∫ x in T ⁻¹' s, stepDensity n v x ∂unitMeasure := by
  let ν : Fin (n + 1) → Measure ℝ := fun i => (unitMeasure.restrict (cell n i)).map T
  have hac (i : Fin (n + 1)) : ν i ≪ unitMeasure :=
    (Measure.map_mono Measure.restrict_le_self hT).absolutelyContinuous.trans hns
  have hint (i : Fin (n + 1)) :
      Integrable (fun x => (n + 1 : ℝ) * v i * ((ν i).rnDeriv unitMeasure x).toReal) unitMeasure :=
    Measure.integrable_toReal_rnDeriv.const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), fun s hs => ?_⟩
  change (∫ x in s, ∑ i, (n + 1 : ℝ) * v i * ((ν i).rnDeriv unitMeasure x).toReal
    ∂unitMeasure) = _
  rw [integral_finsetSum _ (fun i _ => (hint i).integrableOn), integral_stepDensity_on]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv (hac i) s]
  have hν : (ν i).real s = unitMeasure.real (T ⁻¹' s ∩ cell n i) := by
    change ((unitMeasure.restrict (cell n i)).map T).real s = _
    simp only [measureReal_def, Measure.map_apply hT hs, Measure.restrict_apply (hT hs)]
  rw [hν]

/-- For a measurable nonsingular map `T` (`unitMeasure.map T ≪ unitMeasure`), transfer
followed by averaging on the partition gives the step density whose row of masses is
`v ᵥ* transitionMatrix n T`. Without nonsingularity the Radon–Nikodym construction can drop
singular mass, so the identity need not hold. -/
theorem cellAverage_transferStep (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hns : unitMeasure.map T ≪ unitMeasure) (v : Fin (n + 1) → ℝ) :
    cellAverage n (transferStep n T v) = stepDensity n (v ᵥ* transitionMatrix n T) := by
  unfold cellAverage
  congr 1
  funext j
  rw [cellMasses, (transferStep_integrable_and_duality n hT hns v).2 _ (measurableSet_cell n j),
    integral_stepDensity_on, Matrix.vecMul, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Set.inter_comm]
  change _ = v i * ((n + 1 : ℝ) * unitMeasure.real (cell n i ∩ T ⁻¹' cell n j))
  ring

/-- **Ulam discretization on the unit interval.** For a measurable self-map, the matrix of
fractions sent from each source cell to each destination (including itself) is row-stochastic
and has a stationary probability row vector. If the map is nonsingular, transfer followed by
averaging on the partition acts on step-density masses by this matrix. A stationary row of
probability masses gives a nonnegative step density of integral one fixed by the averaged
operator. No uniqueness of the stationary row vector or convergence as the mesh is refined
is asserted. -/
theorem ulam_discretization (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hmap : MapsTo T (Icc 0 1) (Icc 0 1)) :
    let P := transitionMatrix n T
    P ∈ Matrix.rowStochastic ℝ (Fin (n + 1)) ∧
      (∃ p : Fin (n + 1) → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ p ᵥ* P = p) ∧
      (unitMeasure.map T ≪ unitMeasure →
        (∀ v : Fin (n + 1) → ℝ,
          Integrable (transferStep n T v) unitMeasure ∧
          (∀ s : Set ℝ, MeasurableSet s →
            (∫ x in s, transferStep n T v x ∂unitMeasure) =
              ∫ x in T ⁻¹' s, stepDensity n v x ∂unitMeasure) ∧
          cellAverage n (transferStep n T v) = stepDensity n (v ᵥ* P)) ∧
        ∀ p : Fin (n + 1) → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → p ᵥ* P = p →
          (∀ x, 0 ≤ stepDensity n p x) ∧ (∫ x, stepDensity n p x ∂unitMeasure) = 1 ∧
          cellAverage n (transferStep n T p) = stepDensity n p) := by
  dsimp only
  have hs := transitionMatrix_mem_rowStochastic n hT hmap
  refine ⟨hs, MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hs, fun hns =>
    ⟨fun v => ?_, fun p hp h₁ hpfix => ?_⟩⟩
  · obtain ⟨hi, hd⟩ := transferStep_integrable_and_duality n hT hns v
    exact ⟨hi, hd, cellAverage_transferStep n hT hns v⟩
  refine ⟨fun x => Finset.sum_nonneg fun i _ => ?_, ?_, ?_⟩
  · exact Set.indicator_nonneg (fun _ _ => mul_nonneg (mesh_pos n).le (hp i)) x
  · rw [← setIntegral_univ, integral_stepDensity_on]
    simp only [univ_inter, unitMeasure_real_cell]
    calc
      (∑ i, (n + 1 : ℝ) * p i * (1 / (n + 1 : ℝ))) = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(mesh_pos n).ne']
      _ = 1 := h₁
  · rw [cellAverage_transferStep n hT hns, hpfix]

/-- The doubling map on `[0,1]`, with both `1/2` and `1` sent to `0`. -/
noncomputable def doublingMap (x : ℝ) : ℝ :=
  if x = 1 then 0 else if x < 1 / 2 then 2 * x else 2 * x - 1

/-- The doubling map is Borel measurable. -/
theorem measurable_doublingMap : Measurable doublingMap := by
  have h₀ : Measurable (fun x : ℝ => 2 * x) := by fun_prop
  have h₁ : Measurable (fun x : ℝ => 2 * x - 1) := by fun_prop
  exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const
    (Measurable.ite measurableSet_Iio h₀ h₁)

private theorem doublingMap_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    doublingMap x ∈ Ico (0 : ℝ) 1 := by
  unfold doublingMap
  rw [ite_eq_right hx.2.ne]
  split
  · rename_i h
    exact ⟨by linarith [hx.1], by linarith⟩
  · rename_i h
    exact ⟨by linarith [not_lt.mp h], by linarith [hx.2]⟩

/-- The doubling map sends the closed unit interval into itself. -/
theorem mapsTo_doublingMap : MapsTo doublingMap (Icc 0 1) (Icc 0 1) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · exact Ico_subset_Icc_self (doublingMap_mem_Ico ⟨hx.1, h⟩)
  · simp [doublingMap]

private theorem map_restrict_affine (b : ℝ) :
    (volume.restrict (Ico (b / 2) ((b + 1) / 2))).map (fun x => 2 * x - b) =
      ENNReal.ofReal (1 / 2) • unitMeasure := by
  have hf : Measurable (fun x : ℝ => 2 * x - b) := by fun_prop
  have he : (fun x : ℝ => 2 * x - b) ⁻¹' Ico 0 1 = Ico (b / 2) ((b + 1) / 2) := by
    ext x
    simp only [mem_preimage, mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hm : Measurable (fun x : ℝ => 2 * x) := by fun_prop
  have hsub : Measurable (fun x : ℝ => x + -b) := by fun_prop
  have hmap : Measure.map (fun x : ℝ => 2 * x - b) volume = ENNReal.ofReal (1 / 2) • volume := by
    have hcomp : (fun x : ℝ => 2 * x - b) = (fun x : ℝ => x + -b) ∘ (fun x => 2 * x) := by
      funext x
      exact sub_eq_add_neg _ _
    rw [hcomp, ← Measure.map_map hsub hm, Real.map_volume_mul_left (by norm_num),
      Measure.map_smul _ hsub.aemeasurable, (measurePreserving_add_right volume (-b)).map_eq]
    norm_num
  rw [← he, ← Measure.restrict_map hf measurableSet_Ico, hmap, Measure.restrict_smul,
    restrict_Ico_eq_restrict_Icc, unitMeasure]

/-- Lebesgue measure on the unit interval is invariant under the doubling map. Each affine
branch pushes its half of the interval to one half of Lebesgue measure. -/
theorem map_doublingMap_unitMeasure : unitMeasure.map doublingMap = unitMeasure := by
  have h₀ : doublingMap =ᵐ[volume.restrict (Ico (0 : ℝ) (1 / 2))] (fun x => 2 * x - 0) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
    have h : x ≠ 1 := by linarith [hx.2]
    rw [doublingMap, ite_eq_right h, ite_eq_left hx.2, sub_zero]
  have h₁ : doublingMap =ᵐ[volume.restrict (Ico (1 / 2 : ℝ) 1)] (fun x => 2 * x - 1) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
    rw [doublingMap, ite_eq_right hx.2.ne, ite_eq_right (not_lt.mpr hx.1)]
  have hsplit : unitMeasure =
      volume.restrict (Ico 0 (1 / 2 : ℝ)) + volume.restrict (Ico (1 / 2 : ℝ) 1) := by
    rw [unitMeasure, ← restrict_Ico_eq_restrict_Icc, ← Ico_union_Ico_eq_Ico
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num),
      Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico]
  conv_lhs => rw [hsplit]
  rw [Measure.map_add _ _ measurable_doublingMap, Measure.map_congr h₀, Measure.map_congr h₁]
  have hleft := map_restrict_affine 0
  have hright := map_restrict_affine 1
  norm_num only [zero_div, zero_add, one_div, one_add_one_eq_two, div_self, OfNat.ofNat_ne_zero]
    at hleft hright
  rw [hleft, hright, ← add_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private theorem mem_cell_iff_scaled (n : ℕ) (i : Fin (n + 1)) {x : ℝ} (hx : x ≠ 1) :
    x ∈ cell n i ↔ (i.val : ℝ) ≤ x * (n + 1 : ℝ) ∧ x * (n + 1 : ℝ) < i.val + 1 := by
  have hUpper : (i.val + 1 : ℝ) / (n + 1 : ℝ) = 1 →
      (x ≤ (i.val + 1 : ℝ) / (n + 1 : ℝ) ↔ x < (i.val + 1 : ℝ) / (n + 1 : ℝ)) := by
    intro h
    rw [h]
    exact ⟨fun h' => lt_of_le_of_ne h' hx, le_of_lt⟩
  unfold cell
  split
  · rename_i hi
    have hu : (i.val + 1 : ℝ) / (n + 1 : ℝ) = 1 := by rw [hi, div_self (mesh_pos n).ne']
    rw [mem_Icc, hUpper hu]
    exact and_congr (div_le_iff₀ (mesh_pos n)) (lt_div_iff₀ (mesh_pos n))
  · exact and_congr (div_le_iff₀ (mesh_pos n)) (lt_div_iff₀ (mesh_pos n))

private theorem doublingMap_scaled (n k : ℕ) (hn : n + 1 = 2 * k) (i : Fin (n + 1))
    {x : ℝ} (hx : x ≠ 1) (hi : x ∈ cell n i) :
    doublingMap x * (n + 1 : ℝ) = 2 * (x * (n + 1 : ℝ)) -
      ((if i.val < k then 0 else n + 1 : ℕ) : ℝ) := by
  have hk : (n + 1 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hn
  have hi' := (mem_cell_iff_scaled n i hx).mp hi
  have hh : (1 / 2 : ℝ) = k / (n + 1 : ℝ) := (eq_div_iff (mesh_pos n).ne').2 (by linarith)
  unfold doublingMap
  rw [ite_eq_right hx]
  by_cases h : i.val < k
  · have hz : (i.val + 1 : ℝ) ≤ k := by exact_mod_cast (show i.val + 1 ≤ k by omega)
    have hx' : x < 1 / 2 := by
      rw [hh, lt_div_iff₀ (mesh_pos n)]
      exact hi'.2.trans_le hz
    simp only [ite_eq_left h, ite_eq_left hx', Nat.cast_zero, sub_zero]
    ring
  · have hz : (k : ℝ) ≤ i.val := by exact_mod_cast (show k ≤ i.val by omega)
    have hx' : ¬ x < 1 / 2 := by
      rw [hh, not_lt, div_le_iff₀ (mesh_pos n)]
      exact hz.trans hi'.1
    simp only [ite_eq_right h, ite_eq_right hx', Nat.cast_add, Nat.cast_one]
    ring

private theorem integer_overlap (a b : ℕ) (y : ℝ) :
    ((b : ℝ) ≤ y ∧ y < b + 2) ∧ ((a : ℝ) ≤ y ∧ y < a + 1) ↔
      (a = b ∨ a = b + 1) ∧ (a : ℝ) ≤ y ∧ y < a + 1 := by
  constructor
  · rintro ⟨⟨h₀, h₂⟩, ha⟩
    have hlo : b < a + 1 := by exact_mod_cast h₀.trans_lt ha.2
    have hhi : a < b + 2 := by exact_mod_cast ha.1.trans_lt h₂
    exact ⟨by omega, ha⟩
  · rintro ⟨h | h, ha⟩
    · subst a
      exact ⟨⟨ha.1, by linarith [ha.2]⟩, ha⟩
    · subst a
      push_cast at ha ⊢
      exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ha⟩

/-- For an even number `n+1 = 2*k` of cells, source cell `i` has two consecutive destinations
with transition probability `1/2`. Set `a` to `j.val` on the first branch (`i.val < k`),
and to `j.val + (n+1)` on the second branch (`k ≤ i.val`), using the total number of cells
as the shift. The entry is `1/2` exactly when `a` is `2*i.val` or `2*i.val+1`, and zero
otherwise. -/
theorem transitionMatrix_doublingMap_apply (n k : ℕ) (hn : n + 1 = 2 * k)
    (i j : Fin (n + 1)) :
    transitionMatrix n doublingMap i j =
      if let a := j.val + (if i.val < k then 0 else n + 1)
         a = 2 * i.val ∨ a = 2 * i.val + 1 then 1 / 2 else 0 := by
  let q := if i.val < k then 0 else n + 1
  let a := j.val + q
  let S := Ico ((a : ℝ) / (2 * (n + 1 : ℝ))) ((a + 1 : ℝ) / (2 * (n + 1 : ℝ)))
  have hden : 0 < 2 * (n + 1 : ℝ) := by positivity
  have hS : S ⊆ Ico (0 : ℝ) 1 := by
    have ha : a + 1 ≤ 2 * (n + 1) := by
      have hq : q ≤ n + 1 := by dsimp [q]; split <;> omega
      have hj := j.isLt
      dsimp [a]
      omega
    have hhi : (a + 1 : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ hden).2
      have hcast : (a + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by exact_mod_cast ha
      linarith
    have hlo : (0 : ℝ) ≤ a / (2 * (n + 1 : ℝ)) := by positivity
    exact fun _ hx => ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩
  have hset : (cell n i ∩ doublingMap ⁻¹' cell n j) ∩ Ico (0 : ℝ) 1 =
      if a = 2 * i.val ∨ a = 2 * i.val + 1 then S else ∅ := by
    ext x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · have hTx := doublingMap_mem_Ico hx
      have hi := mem_cell_iff_scaled n i hx.2.ne
      have hj := mem_cell_iff_scaled n j hTx.2.ne
      have hs : x ∈ S ↔ (a : ℝ) ≤ 2 * (x * (n + 1 : ℝ)) ∧
          2 * (x * (n + 1 : ℝ)) < a + 1 := by
        change (_ ≤ x ∧ x < _) ↔ _
        rw [div_le_iff₀ hden, lt_div_iff₀ hden]
        ring_nf
      have hcore : x ∈ cell n i ∩ doublingMap ⁻¹' cell n j ↔
          (a = 2 * i.val ∨ a = 2 * i.val + 1) ∧ x ∈ S := by
        constructor
        · intro hm
          have hval := doublingMap_scaled n k hn i hx.2.ne hm.1
          have hsource := hi.mp hm.1
          have hdest := hj.mp hm.2
          rw [hval] at hdest
          rw [hs]
          apply (integer_overlap a (2 * i.val) _).mp
          push_cast [a]
          exact ⟨⟨by linarith [hsource.1], by linarith [hsource.2]⟩,
            ⟨by linarith [hdest.1], by linarith [hdest.2]⟩⟩
        · rintro ⟨ha, hxs⟩
          obtain ⟨hsource, hdest⟩ := (integer_overlap a (2 * i.val) _).mpr ⟨ha, hs.mp hxs⟩
          push_cast [a] at hsource hdest
          have hmem : x ∈ cell n i := hi.mpr ⟨by linarith [hsource.1], by linarith [hsource.2]⟩
          have hval := doublingMap_scaled n k hn i hx.2.ne hmem
          refine ⟨hmem, hj.mpr ?_⟩
          rw [hval]
          exact ⟨by linarith [hdest.1], by linarith [hdest.2]⟩
      by_cases ha : a = 2 * i.val ∨ a = 2 * i.val + 1 <;> simp [hx, hcore, ha]
    · have hs : x ∉ S := fun h => hx (hS h)
      split <;> simp [hx, hs]
  change (n + 1 : ℝ) * unitMeasure.real (cell n i ∩ doublingMap ⁻¹' cell n j) =
    if a = 2 * i.val ∨ a = 2 * i.val + 1 then 1 / 2 else 0
  have hm := (measurableSet_cell n i).inter (measurable_doublingMap (measurableSet_cell n j))
  rw [unitMeasure, ← restrict_Ico_eq_restrict_Icc, measureReal_restrict_apply hm, hset]
  split
  · have ha : (a : ℝ) ≤ a + 1 := by linarith
    dsimp only [S]
    rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right ha hden.le), ← sub_div,
      add_sub_cancel_left]
    field_simp [(mesh_pos n).ne']
  · simp

/-- If a measurable map preserves Lebesgue measure on the unit interval, every column
of its Ulam matrix sums to one. -/
theorem transitionMatrix_mem_colStochastic (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hpres : unitMeasure.map T = unitMeasure) :
    transitionMatrix n T ∈ Matrix.colStochastic ℝ (Fin (n + 1)) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun _ _ => mul_nonneg (mesh_pos n).le ENNReal.toReal_nonneg, fun j => ?_⟩
  let s : Fin (n + 1) → Set ℝ := fun i => cell n i ∩ T ⁻¹' cell n j
  have hd : Pairwise (Disjoint on s) := by
    intro i k hik
    change Disjoint (s i) (s k)
    exact (pairwiseDisjoint_cell n hik).mono inter_subset_left inter_subset_left
  have hc := measurableSet_cell n j
  have hm (i) : MeasurableSet (s i) := (measurableSet_cell n i).inter (hT hc)
  have hu : (⋃ i, s i) = Icc (0 : ℝ) 1 ∩ T ⁻¹' cell n j := by
    rw [← iUnion_cell n, iUnion_inter]
  have he : unitMeasure.real (Icc (0 : ℝ) 1 ∩ T ⁻¹' cell n j) =
      (unitMeasure.map T).real (cell n j) := by
    simp only [measureReal_def, Measure.map_apply hT hc, unitMeasure,
      Measure.restrict_apply (measurableSet_Icc.inter (hT hc)), Measure.restrict_apply (hT hc)]
    congr 2
    ext x
    simp [and_assoc, and_comm]
  change (∑ i, (n + 1 : ℝ) * unitMeasure.real (s i)) = 1
  rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hd hm, hu, he, hpres, unitMeasure_real_cell]
  exact mul_div_cancel₀ 1 (mesh_pos n).ne'

/-- On an even mesh each row of the doubling matrix has exactly two nonzero entries,
at consecutive destinations. Both entries are `1/2`. -/
theorem transitionMatrix_doublingMap_row (n k : ℕ) (hn : n + 1 = 2 * k) (i : Fin (n + 1)) :
    ∃ j₀ j₁ : Fin (n + 1), j₀.val + 1 = j₁.val ∧
      ∀ j, transitionMatrix n doublingMap i j = if j = j₀ ∨ j = j₁ then 1 / 2 else 0 := by
  let q := if i.val < k then 0 else n + 1
  have hi := i.isLt
  have hq : q ≤ 2 * i.val ∧ 2 * i.val + 1 < q + (n + 1) := by dsimp [q]; split <;> omega
  let p := 2 * i.val - q
  have hp : p + q = 2 * i.val := Nat.sub_add_cancel hq.1
  let j₀ : Fin (n + 1) := ⟨p, by omega⟩
  let j₁ : Fin (n + 1) := ⟨p + 1, by omega⟩
  refine ⟨j₀, j₁, rfl, fun j => ?_⟩
  rw [transitionMatrix_doublingMap_apply n k hn]
  change (if j.val + q = 2 * i.val ∨ j.val + q = 2 * i.val + 1 then (1 / 2 : ℝ) else 0) = _
  have he : (j.val + q = 2 * i.val ∨ j.val + q = 2 * i.val + 1) ↔ j = j₀ ∨ j = j₁ := by
    simp only [Fin.ext_iff, j₀, j₁]
    omega
  simp only [he]

/-- The row with mass `1/(n+1)` in every cell is stationary for the doubling matrix for
any mesh size, since each column sums to one. -/
theorem uniform_vecMul_transitionMatrix_doublingMap (n : ℕ) :
    (fun _ => 1 / (n + 1 : ℝ)) ᵥ* transitionMatrix n doublingMap =
      fun _ => 1 / (n + 1 : ℝ) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic
      (transitionMatrix_mem_colStochastic n measurable_doublingMap map_doublingMap_unitMeasure),
    mul_one]

/-- Uniform cell masses represent density one at every point of the unit interval. -/
theorem stepDensity_uniform_on_unit (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    stepDensity n (fun _ => 1 / (n + 1 : ℝ)) x = 1 := by
  rw [← iUnion_cell n] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  unfold stepDensity
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hi]
    exact mul_div_cancel₀ 1 (mesh_pos n).ne'
  · intro j _ hj
    have hn : x ∉ cell n j := fun h => Set.disjoint_left.mp (pairwiseDisjoint_cell n hj) h hi
    exact Set.indicator_of_notMem hn _
  · simp

/-- The uniform step density is an exact invariant density of the doubling map. This is
invariance almost everywhere under transfer itself, not only after cell averaging. -/
theorem transferStep_doublingMap_uniform (n : ℕ) :
    transferStep n doublingMap (fun _ => 1 / (n + 1 : ℝ)) =ᵐ[unitMeasure]
      stepDensity n (fun _ => 1 / (n + 1 : ℝ)) := by
  have hpres : unitMeasure.map doublingMap ≪ unitMeasure :=
    Measure.absolutelyContinuous_of_eq map_doublingMap_unitMeasure
  have h := transferStep_integrable_and_duality n measurable_doublingMap hpres
    (fun _ => 1 / (n + 1 : ℝ))
  have ha : stepDensity n (fun _ => 1 / (n + 1 : ℝ)) =ᵐ[unitMeasure] fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact stepDensity_uniform_on_unit n hx
  refine (h.1.ae_eq_of_forall_setIntegral_eq _ _ (integrable_const 1) ?_).trans ha.symm
  intro s hs _
  rw [h.2 s hs, integral_congr_ae (ae_restrict_of_ae ha), setIntegral_const, setIntegral_const]
  have he : unitMeasure.real (doublingMap ⁻¹' s) = unitMeasure.real s := by
    conv_rhs => rw [← map_doublingMap_unitMeasure]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_doublingMap hs]
  rw [he]

end MathlibExt.Dynamics.UlamDiscretization
