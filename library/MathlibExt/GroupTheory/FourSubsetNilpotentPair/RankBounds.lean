/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FourSubsetNilpotentPair.WordIntegrals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A dimension bound for two-generator presentations

If the group were finite, gradients would account for all edge labels satisfying the
relator constraints. For sufficiently few low-weight relators, rank-nullity then forces
unbounded growth in the dimensions of the layers of the function space.
-/

noncomputable section

namespace FourSubsetNilpotentPair

open Module PresentedGroup

local notation "K" => ZMod 2
local notation "W" => FreeGroup Bool
local notation "t" => (3 / 5 : ℚ)

variable (R : Set W)
local notation "Q" => PresentedGroup R

private def dimension (n : ℕ) := finrank K (layer Q n)

private def gradient (n : ℕ) : layer Q (n + 1) →ₗ[K] (Bool → layer Q n) :=
  LinearMap.pi fun b ↦ ((diff (PresentedGroup.of b)).comp (layer Q (n + 1)).subtype).codRestrict
    (layer Q n) (fun f ↦ mem_layer_succ.mp f.property _)

private lemma constant_in_ker (n : ℕ) : Nontrivial (gradient R n).ker := by
  let f : layer Q (n + 1) := ⟨fun _ ↦ 1, mem_layer_succ.mpr fun g ↦ by
    have he : diff g (fun _ ↦ 1) = 0 := by ext; simp [diff_apply]
    rw [he]
    exact zero_mem _⟩
  have hf : f ∈ (gradient R n).ker := by
    apply LinearMap.mem_ker.mpr
    funext b
    apply Subtype.ext
    funext x
    change diff (PresentedGroup.of b) (fun _ ↦ 1) x = 0
    simp [diff_apply]
  exact ⟨⟨⟨f, hf⟩, 0, fun e ↦ one_ne_zero (congrArg (fun v : (gradient R n).ker ↦ v.val.val 1) e)⟩⟩

private def labels (n : ℕ) : (Bool → layer Q n) →ₗ[K] (Bool → Q → K) :=
  LinearMap.pi fun b ↦ (layer Q n).subtype.comp (LinearMap.proj b)

variable {ι : Type} (n : ℕ) (w : ι → W) (d : ι → ℕ) (hw : ∀ i, Weight R (w i) (d i))

private def constraints (hw : ∀ i, Weight R (w i) (d i)) :
    (Bool → layer Q n) →ₗ[K] ((i : ι) → layer Q (n + 1 - d i)) :=
  LinearMap.pi fun i ↦ ((integral R (w i)).comp (labels R n)).codRestrict _
    (fun h ↦ hw i n _ fun b ↦ (h b).property)

include hw in
private lemma dim_bound [Fintype ι] [Finite Q]
    (cover : ∀ r ∈ R, r ∈ Set.range w ∨ ∃ k ≥ n + 1, Weight R r k) :
    1 + 2 * dimension R n ≤ dimension R (n + 1) + ∑ i, dimension R (n + 1 - d i) := by
  classical
  let c := constraints R n w d hw
  let g := gradient R n
  have hcg : c.ker ≤ g.range := by
    intro h hc
    have hz (r : W) (hr : r ∈ R) : integral R r (labels R n h) = 0 := by
      rcases cover r hr with ⟨i, rfl⟩ | ⟨k, hk, hrk⟩
      · exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hc) i)
      · have he := hrk n (labels R n h) fun b ↦ (h b).property
        rwa [Nat.sub_eq_zero_of_le hk, layer_zero, Submodule.mem_bot] at he
    obtain ⟨f, hf, he⟩ := potential R (labels R n h) (fun b ↦ (h b).property) hz
    exact ⟨⟨f, hf⟩, funext fun b ↦ Subtype.ext (he b)⟩
  have hker := Submodule.finrank_mono hcg
  have hrange := c.range.finrank_le
  rw [finrank_pi_fintype] at hrange
  have hc := c.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, Fintype.sum_bool] at hc
  have hg := g.finrank_range_add_finrank_ker
  have : Nontrivial g.ker := constant_in_ker R n
  have hp := Module.finrank_pos (R := K) (M := g.ker)
  unfold dimension
  omega

-- Pay for a degree d constraint using d - 1 previous growth inequalities. Multiplying
-- by t keeps the power at d, exactly the exponent in the hypothesis on the relators.
private lemma discount (D : ℕ → ℕ) (h₀ : D 0 = 0)
    (ih : ∀ m < n, 1 + (5 / 3 : ℚ) * D m ≤ D (m + 1)) (k : ℕ) (hk : 0 < k) :
    t * D (n + 1 - k) ≤ t ^ k * D n := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk h =>
    by_cases hkn : k ≤ n
    · have hi := ih (n - k) (by omega)
      rw [show n - k + 1 = n + 1 - k by omega] at hi
      rw [show n + 1 - (k + 1) = n - k by omega, pow_succ]
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ k + 1), h₀]
      simp only [Nat.cast_zero, mul_zero]
      positivity

/-- A two-generator presentation is infinite if, for each `n`, a finite list covering all
relators of weight below `n+1` has total cost at most `1/10`, at `3/5` to the weight per entry.
Repetitions are allowed, and the lists need not be nested. -/
public theorem infinite_of_weight {I : ℕ → Type} [∀ m, Fintype (I m)]
    (word : ∀ m, I m → W) (degree : ∀ m, I m → ℕ)
    (pos : ∀ m i, 0 < degree m i) (bound : ∀ m i, Weight R (word m i) (degree m i))
    (cover : ∀ m r, r ∈ R → r ∈ Set.range (word m) ∨ ∃ k ≥ m + 1, Weight R r k)
    (cost : ∀ m, ∑ i, t ^ degree m i ≤ 1 / 10) : Infinite Q := by
  classical
  refine ⟨fun hfin ↦ ?_⟩
  let : Fintype Q := Fintype.ofFinite Q
  let D := dimension R
  have h₀ : D 0 = 0 := by simp [D, dimension, layer_zero]
  have step (m : ℕ) : 1 + (5 / 3 : ℚ) * D m ≤ D (m + 1) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have he : (1 : ℚ) + 2 * D m ≤ D (m + 1) + ∑ i, (D (m + 1 - degree m i) : ℚ) := by
        exact_mod_cast dim_bound R m (word m) (degree m) (bound m) (cover m)
      have hc : t * (∑ i, (D (m + 1 - degree m i) : ℚ)) ≤ 1 / 10 * D m := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost m) (Nat.cast_nonneg _))
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ discount m D h₀ ih _ (pos m i)
      linarith [Nat.cast_nonneg (α := ℚ) (D m)]
  have growth (m : ℕ) : m ≤ D m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have h : (D m : ℚ) + 1 ≤ D (m + 1) := by
        linarith [step m, Nat.cast_nonneg (α := ℚ) (D m)]
      exact (Nat.succ_le_succ ih).trans (by exact_mod_cast h)
  have h := (growth (Fintype.card Q + 1)).trans (Submodule.finrank_le (layer Q _))
  rw [finrank_pi] at h
  omega

end FourSubsetNilpotentPair
