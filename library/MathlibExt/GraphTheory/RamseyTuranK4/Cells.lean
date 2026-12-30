/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small measurable cells on a sphere

Quantizing each coordinate at scale $h^{-2}$ gives cells within distance $1/h$ of their
representatives. Empty cells have an arbitrary representative and carry no mass.
-/

open Metric Set Finset

namespace MathlibExt.GraphTheory.RamseyTuranK4

private abbrev E (h : ℕ) := EuclideanSpace ℝ (Fin h)
local notation "UnitSphere" d:max => sphere (0 : EuclideanSpace ℝ (Fin d)) 1
private abbrev Ind (h : ℕ) := Fin h → Fin (2 * h ^ 2 + 1)

private theorem abs_coord_le {h : ℕ} (x : UnitSphere h) (i : Fin h) : |(x : E h) i| ≤ 1 := by
  simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp x.property] using
    PiLp.norm_apply_le (x : E h) i

private noncomputable def index {h : ℕ} (x : UnitSphere h) (i : Fin h) : Fin (2 * h ^ 2 + 1) :=
  ⟨⌊((x : E h) i + 1) * (h : ℝ) ^ 2⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (abs_coord_le x i)).2])
      (sq_nonneg _)))⟩

private theorem index_measurable (h : ℕ) : Measurable (index (h := h)) := by
  refine Measurable.of_eval fun i ↦ ?_
  let J (t : ℕ) : Fin (2 * h ^ 2 + 1) := ⟨min t (2 * h ^ 2), Nat.lt_succ_of_le (min_le_right ..)⟩
  have hproj : Measurable (fun x : UnitSphere h ↦ (x : E h) i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) i).comp continuous_subtype_val).measurable
  have hmeas := (measurable_of_countable J).comp
    (((hproj.add_const 1).mul_const ((h : ℝ) ^ 2)).nat_floor)
  convert hmeas using 1
  funext x
  apply Fin.ext
  exact (min_eq_left (Nat.le_of_lt_succ (index x i).isLt)).symm

private theorem dist_le_of_index_eq {h : ℕ} (hh : 0 < h) {x y : UnitSphere h}
    (he : index x = index y) : dist x y ≤ 1 / (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0 : ℝ) < h := by positivity
  have hxy (i : Fin h) : |(x : E h) i - (y : E h) i| ≤ 1 / (h : ℝ) ^ 2 := by
    have he' := congrArg Fin.val (congrFun he i)
    change ⌊((x : E h) i + 1) * (h : ℝ) ^ 2⌋₊ = ⌊((y : E h) i + 1) * (h : ℝ) ^ 2⌋₊ at he'
    have hh₁ (z : UnitSphere h) : 0 ≤ ((z : E h) i + 1) * (h : ℝ) ^ 2 :=
      mul_nonneg (by linarith [(abs_le.mp (abs_coord_le z i)).1]) (sq_nonneg _)
    have lx := Nat.floor_le (hh₁ x)
    have ly := Nat.floor_le (hh₁ y)
    have ux := Nat.lt_floor_add_one (((x : E h) i + 1) * (h : ℝ) ^ 2)
    have uy := Nat.lt_floor_add_one (((y : E h) i + 1) * (h : ℝ) ^ 2)
    rw [he'] at lx ux
    rw [abs_le, ← neg_div, div_le_iff₀ (sq_pos_of_pos hp), le_div_iff₀ (sq_pos_of_pos hp)]
    constructor <;> linarith
  have hn : ‖(x : E h) - (y : E h)‖ ^ 2 ≤ (h : ℝ) * (1 / (h : ℝ) ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa using sum_le_card_nsmul univ _ ((1 / (h : ℝ) ^ 2) ^ 2) (fun i _ ↦
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2))
  change ‖(x : E h) - (y : E h)‖ ≤ 1 / (h : ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hn.trans
  field_simp
  nlinarith only [hh', mul_nonneg hp.le (sub_nonneg.mpr hh')]

/-- **Finite measurable sphere discretization.** In positive dimension $h$, the Euclidean unit
sphere admits a measurable labeling by $(2h^2+1)^h$ labels and a representative unit vector for
each label, such that every point is within $1/h$ of the representative of its label. -/
public theorem exists_sphere_labels {h : ℕ} (hh : 0 < h) :
    ∃ (q : UnitSphere h → Fin ((2 * h ^ 2 + 1) ^ h))
      (p : Fin ((2 * h ^ 2 + 1) ^ h) → UnitSphere h), Measurable q ∧
        ∀ x, dist x (p (q x)) ≤ 1 / (h : ℝ) := by
  classical
  let e : Ind h ≃ Fin ((2 * h ^ 2 + 1) ^ h) := Fintype.equivFinOfCardEq (by simp [Ind])
  let q := e ∘ index (h := h)
  let z : UnitSphere h := ⟨EuclideanSpace.single ⟨0, hh⟩ (1 : ℝ), by
    simp [EuclideanSpace.single]⟩
  let p i := if H : ∃ x, q x = i then H.choose else z
  refine ⟨q, p, (measurable_of_countable e).comp (index_measurable h), fun x ↦ ?_⟩
  have hx : ∃ y, q y = q x := ⟨x, rfl⟩
  apply dist_le_of_index_eq hh
  apply e.injective
  change q x = q (p (q x))
  simpa only [p, dite_eq_left hx] using hx.choose_spec.symm

end MathlibExt.GraphTheory.RamseyTuranK4
