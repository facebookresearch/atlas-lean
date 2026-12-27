/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.TidalEquilibrium
import PhyslibExt.EarthScience.TidalEquilibrium.Stationary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The factor of three for a circular binary

Take equal masses m, moments 1/3 and 2/3, and GM = 1. At unit radius and
unit angular speed the spin momentum has length one and the orbital momentum
has length m/2. The orbit normal has three nonzero components.
-/

open Matrix PhyslibExt.EarthScience.TidalEquilibrium
open WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

/-- A unit vector with a nonzero component along each axis. -/
private noncomputable def axis : Fin 3 → ℝ := ![2 / 3, -2 / 3, 1 / 3]

/-- The circular synchronous binary at unit radius. -/
private noncomputable def binary : TidalState := (axis, axis, axis, 1, 0)

private lemma synchronous {m : ℝ} (hm : 0 < m) :
    IsTidalEquilibrium (1 / (m + m)) m m (1 / 3) (2 / 3) binary := by
  have hG : 0 < 1 / (m + m) := by positivity
  have hC : 0 < (1 / 3 + 2 / 3 : ℝ) := by norm_num
  have hD : 0 < (1 / 3 * (2 / 3) / (1 / 3 + 2 / 3) : ℝ) := by norm_num
  have hx : TidalAdmissible binary := by
    norm_num [TidalAdmissible, binary, axis, dotProduct, Fin.sum_univ_succ]
  have horb : orbitalScale (1 / (m + m)) m m binary = m / 2 := by
    rw [orbitalScale, div_mul_cancel₀ _ (add_pos hm hm).ne']
    simp only [binary, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one, Real.sqrt_one]
    rw [← two_mul]
    field_simp
  have hh : tidalH (1 / (m + m)) m m = m / 2 := by
    rw [tidalH, div_mul_cancel₀ _ (add_pos hm hm).ne', Real.one_rpow, mul_one, ← two_mul]
    field_simp
  refine (critical_iff hG hm hm hC hx rfl).mpr ?_
  refine (reduced_critical_iff hC hD (pow_pos (tidalH_pos hG hm hm) 3)
    (coordinates_valid hG hm hm hx)).mpr ⟨sub_self _, rfl, ?_⟩
  rw [coordinates_sq _ _ _ hx, horb, hh]
  change (1 / 3 : ℝ) • axis + (2 / 3 : ℝ) • axis +
    orbitalScale (1 / (m + m)) m m binary • axis =
    _ • (orbitalScale (1 / (m + m)) m m binary • axis)
  rw [horb, ← add_smul, ← add_smul, smul_smul]
  congr 1
  norm_num
  field_simp
  ring

/-- Strict minimality on the level set of this binary. -/
private noncomputable def strictMinimum (m : ℝ) : Prop :=
  let G := 1 / (m + m)
  let L := tidalAngMom G m m (1 / 3) (2 / 3) binary
  let E := tidalEnergy G m m (1 / 3) (2 / 3)
  ∃ δ > 0, ∀ y : TidalState, TidalAdmissible y →
    tidalAngMom G m m (1 / 3) (2 / 3) y = L → y ≠ binary →
    dist y binary < δ → E binary < E y

private lemma minimum_test {m : ℝ} (hm : 0 < m) : strictMinimum m ↔ 6 < m := by
  have hG : 0 < 1 / (m + m) := by positivity
  have h := (darwin_counselman_tidal_equilibrium_stability _ _ _ _ _
    hG hm hm (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3)).2.2
    binary (synchronous hm)
  have hn : meanMotion (1 / (m + m) * (m + m)) binary.2.2.2.1 = 1 := by
    rw [div_mul_cancel₀ _ (add_pos hm hm).ne']
    norm_num [meanMotion, binary]
  have hh : tidalH (1 / (m + m)) m m = m / 2 := by
    rw [tidalH, div_mul_cancel₀ _ (add_pos hm hm).ne', Real.one_rpow, mul_one, ← two_mul]
    field_simp
  refine h.1.trans ?_
  rw [hn, hh, Real.one_rpow, mul_one, mul_one, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  norm_num

example : ¬ strictMinimum 4 := by
  rw [minimum_test (by norm_num)]
  norm_num

example : IsTidalEquilibrium (1 / (6 + 6)) 6 6 (1 / 3) (2 / 3) binary ∧
    ¬ strictMinimum 6 := by
  refine ⟨synchronous (by norm_num), ?_⟩
  rw [minimum_test (by norm_num)]
  exact lt_irrefl _

example : strictMinimum 8 := (minimum_test (by norm_num)).mpr (by norm_num)

-- At equality the orbit is the only equilibrium on its level set.
example :
    {x | IsTidalEquilibrium (1 / 12) 6 6 (1 / 3) (2 / 3) x ∧
      tidalAngMom (1 / 12) 6 6 (1 / 3) (2 / 3) x = (4 : ℝ) • axis}.ncard = 1 := by
  have hL : (4 : ℝ) • axis ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    norm_num [axis] at h₀
  have hc := equilibrium_count (by norm_num : (0 : ℝ) < 1 / 12)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3) hL
  rw [hc]
  have hu : axis ⬝ᵥ axis = 1 := by norm_num [axis, dotProduct, Fin.sum_univ_succ]
  rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, ← sq,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [tidalH]
