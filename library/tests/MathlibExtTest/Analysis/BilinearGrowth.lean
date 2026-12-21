/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.BilinearGrowth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Regressions for order-sensitive bracketings and a growth rate known exactly. -/

open BilinearGrowth

noncomputable section

namespace BilinearGrowthTest

private def e₀ (i : Bool) : ℝ := if i then 0 else 1
private def e₁ (i : Bool) : ℝ := if i then 1 else 0

private def mixing : System Bool where
  seed := e₀
  mul := (ContinuousLinearMap.proj (R := ℝ) false).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) true).smulRight e₀ +
      (ContinuousLinearMap.proj (R := ℝ) false).smulRight e₁)

private theorem mixing_mul (x y : Bool → ℝ) (i : Bool) :
    mixing.mul x y i = x false * y (!i) := by
  cases i <;> simp [mixing, e₀, e₁, ContinuousLinearMap.smulRight_apply]

private theorem mixing_seed (i : Bool) : mixing.seed i = e₀ i := rfl

private def leftThree : BinaryTree Unit := .node () (.node () .nil .nil) .nil
private def rightThree : BinaryTree Unit := .node () .nil (.node () .nil .nil)

private theorem mixing_left : mixing.eval leftThree = 0 := by
  funext i
  cases i <;> norm_num [leftThree, System.eval, mixing_mul, mixing_seed, e₀]

private theorem mixing_right : mixing.eval rightThree = e₀ := by
  funext i
  cases i <;> norm_num [rightThree, System.eval, mixing_mul, mixing_seed, e₀]

example : mixing.CanProduceZero := ⟨leftThree, mixing_left⟩

-- The admissible values include both shapes; the index counts internal nodes, not leaves.
example : (0 : ℝ) ∈ mixing.entries 2 ∧ (1 : ℝ) ∈ mixing.entries 2 := by
  constructor
  · exact mixing.mem_entries_iff.mpr ⟨leftThree, rfl, false, congrFun mixing_left false⟩
  · apply mixing.mem_entries_iff.mpr
    refine ⟨rightThree, rfl, false, ?_⟩
    norm_num [mixing_right, e₀]

-- At one leaf the maximum selects the larger seed coordinate, not the smaller one.
example : mixing.largestEntry 0 = 1 := by
  apply le_antisymm
  · obtain ⟨t, ht, i, hi⟩ := mixing.mem_entries_iff.mp
      (show mixing.largestEntry 0 ∈ mixing.entries 0 from Finset.max'_mem _ _)
    cases t with
    | nil =>
      rw [← hi]
      cases i <;> norm_num [System.eval, mixing, e₀]
    | node _ l r =>
      simp only [BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.numNodes] at ht
      omega
  · exact Finset.le_max' _ _ (mixing.mem_entries_iff.mpr ⟨.nil, rfl, false, rfl⟩)

-- At two leaves the nonzero entry comes from the other coordinate.
example : (1 : ℝ) ∈ mixing.entries 1 := by
  apply mixing.mem_entries_iff.mpr
  refine ⟨.node () .nil .nil, rfl, true, ?_⟩
  norm_num [System.eval, mixing_mul, mixing_seed, e₀]

example : mixing.IsNonnegative ∧ ¬ mixing.IsPositive := by
  constructor
  · refine ⟨?_, fun x y hx hy i => ?_⟩
    · intro i
      cases i <;> norm_num [mixing, e₀]
    · rw [mixing_mul]
      exact mul_nonneg (hx false) (hy (!i))
  · intro h
    have := h.2 true
    norm_num [mixing, e₀] at this

private def projUnit : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ()

private def scalar : System Unit where
  seed := fun _ => 2
  mul := projUnit.smulRight (projUnit.smulRight (1 : Unit → ℝ))

private theorem scalar_eval (t : BinaryTree Unit) : scalar.eval t () = (2 : ℝ) ^ t.numLeaves := by
  induction t with
  | nil => simp [System.eval, scalar]
  | node _ l r hl hr =>
    rw [System.eval]
    change scalar.eval l () * (scalar.eval r () * 1) = _
    rw [mul_one, hl, hr, BinaryTree.numLeaves, pow_add]

private theorem scalar_max (n : ℕ) : scalar.largestEntry n = (2 : ℝ) ^ (n + 1) := by
  obtain ⟨t, ht, ⟨⟩, h⟩ := scalar.mem_entries_iff.mp
    (show scalar.largestEntry n ∈ scalar.entries n from Finset.max'_mem _ _)
  rw [← h, scalar_eval, ht]

example : scalar.largestEntry 1 = 4 := by norm_num [scalar_max]

private theorem scalar_root (n : ℕ) : scalar.rootEntry n = 2 := by
  rw [System.rootEntry, scalar_max, ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)),
    mul_inv_cancel₀ (by positivity : ((↑(n + 1) : ℝ)) ≠ 0), Real.rpow_one]

example : scalar.growthRate = 2 := by
  unfold System.growthRate
  simp [show scalar.rootEntry = fun _ => 2 from funext scalar_root, Filter.limsup_const]


-- Regressions for positivity, zero production, and the use of a limit superior.

-- A positive system: the seed is strictly positive and products of nonnegative vectors are
-- nonnegative.
example : scalar.IsPositive := by
  refine ⟨⟨fun _ => by norm_num [scalar], fun x y hx hy _ => ?_⟩, fun _ => by norm_num [scalar]⟩
  change 0 ≤ x () * (y () * 1)
  rw [mul_one]
  exact mul_nonneg (hx ()) (hy ())

private def projector : System Bool where
  seed := e₀
  mul := (ContinuousLinearMap.proj (R := ℝ) false).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) false).smulRight e₀)

private theorem projector_eval (t : BinaryTree Unit) : projector.eval t = e₀ := by
  induction t with
  | nil => rfl
  | node _ l r hl hr =>
    funext i
    rw [System.eval, hl, hr]
    cases i <;> simp [projector, e₀, ContinuousLinearMap.smulRight_apply]

-- Every bracketing has a zero coordinate, but none is the zero vector.
example : ¬ projector.CanProduceZero := by
  rintro ⟨t, ht⟩
  have h := congrFun ht false
  rw [projector_eval] at h
  norm_num [e₀] at h

private def halving : System Unit where
  seed := fun _ => 2
  mul := projUnit.smulRight (projUnit.smulRight (fun _ => (1 / 2 : ℝ)))

private theorem halving_eval (t : BinaryTree Unit) : halving.eval t () = 2 := by
  induction t with
  | nil => rfl
  | node _ l r hl hr =>
    rw [System.eval]
    change halving.eval l () * (halving.eval r () * (1 / 2)) = 2
    rw [hl, hr]
    norm_num

private theorem halving_max (n : ℕ) : halving.largestEntry n = 2 := by
  obtain ⟨t, -, ⟨⟩, h⟩ := halving.mem_entries_iff.mp
    (show halving.largestEntry n ∈ halving.entries n from Finset.max'_mem _ _)
  rw [← h, halving_eval]

-- The roots `2 ^ (1 / (n + 1))` decrease to `1`: the growth rate is `1`, although the first
-- root, and hence the supremum of the roots, is `2`.
example : halving.growthRate = 1 := by
  have hroot :
      halving.rootEntry = fun n : ℕ => Real.exp (Real.log 2 * ((↑(n + 1) : ℝ))⁻¹) := by
    funext n
    rw [System.rootEntry, halving_max, Real.rpow_def_of_pos (by norm_num)]
  have h0 : Filter.Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => ?_
    push_cast
    rw [one_div]
  unfold System.growthRate
  rw [hroot]
  apply Filter.Tendsto.limsup_eq
  have h := (Real.continuous_exp.tendsto _).comp (h0.const_mul (Real.log 2))
  simpa [Function.comp_def] using h

private def cyclic : System Bool where
  seed := fun i => if i then 0 else 2
  mul := (ContinuousLinearMap.proj (R := ℝ) true).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) true).smulRight e₀) +
    (ContinuousLinearMap.proj (R := ℝ) false).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) false).smulRight e₁)

private theorem cyclic_mul (x y : Bool → ℝ) (i : Bool) :
    cyclic.mul x y i = x (!i) * y (!i) := by
  cases i <;> simp [cyclic, e₀, e₁, ContinuousLinearMap.smulRight_apply]

private theorem cyclic_nonneg : cyclic.IsNonnegative := by
  refine ⟨fun i => ?_, fun x y hx hy i => ?_⟩
  · cases i <;> norm_num [cyclic]
  · rw [cyclic_mul]
    exact mul_nonneg (hx _) (hy _)

private def comb : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () (.node () .nil .nil) (.node () .nil (comb k))

private theorem comb_numLeaves (k : ℕ) : (comb k).numLeaves = 3 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comb, BinaryTree.numLeaves, ih]
    ring

private theorem cyclic_seed_false : cyclic.seed false = 2 := rfl

private theorem cyclic_seed_true : cyclic.seed true = 0 := rfl

private theorem cyclic_comb (k : ℕ) :
    cyclic.eval (comb k) false = 2 ^ (3 * k + 1) ∧ cyclic.eval (comb k) true = 0 := by
  induction k with
  | zero => simp [comb, System.eval, cyclic_seed_false, cyclic_seed_true]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [comb, System.eval, cyclic_mul, Bool.not_false, Bool.not_true, cyclic_seed_false,
      cyclic_seed_true, h1, h2]
    exact ⟨by ring, by ring⟩

-- Bracketings of `3 k + 1` copies can reach `2 ^ (3 k + 1)` at one coordinate. These
-- arbitrarily late witnesses force the limit superior to be at least `2`.
example : 2 ≤ cyclic.growthRate := by
  obtain ⟨b, hb⟩ := cyclic.exists_rootEntry_bound cyclic_nonneg
  refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨b, hb⟩)
  refine Filter.frequently_atTop.mpr fun N => ⟨3 * N, by omega, ?_⟩
  have hmem : (2 : ℝ) ^ (3 * N + 1) ∈ cyclic.entries (3 * N) :=
    cyclic.mem_entries_iff.mpr ⟨comb N, comb_numLeaves N, false, (cyclic_comb N).1⟩
  have hle : (2 : ℝ) ^ (3 * N + 1) ≤ cyclic.largestEntry (3 * N) := Finset.le_max' _ _ hmem
  unfold System.rootEntry
  calc (2 : ℝ) = ((2 : ℝ) ^ (3 * N + 1)) ^ ((↑(3 * N + 1) : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast_mul (by norm_num),
          mul_inv_cancel₀ (by positivity : ((↑(3 * N + 1) : ℝ)) ≠ 0), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hle (by positivity)

end BilinearGrowthTest
