/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Drive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three empirical budgets and the finite-square errors
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy Census Rates Filter Topology

/-- Sum of a degree test against the reference upper bounds on a square. -/
def chart (s : Slab) (u : ℝ) (K : ℕ) (f : TestFn) : ℝ :=
  ∑ ij ∈ square K, f ij.1 ij.2 * s.bound u ij.1 ij.2

private theorem chart_eq (s : Slab) (u : ℝ) (K : ℕ) (f : TestFn) :
    chart s u K f = weight s u K (fun i j => f i j * s.U u i j) * s.B u ^ 2 := by
  rw [chart,weight,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  simp only [square,mem_product,mem_Ico] at hij
  rw [Slab.bound,mul_assoc _ (s.B u ^ _) (s.B u^2),← pow_add,Nat.sub_add_cancel (by omega)]
  ring

private theorem size_chart (s : Slab) (u : ℝ) (K : ℕ) :
    chart s u K totalMixed = weight s u K (sizeTerm s u) * s.B u^2 := by
  rw [chart_eq,weight,weight]
  apply congrArg (· * s.B u^2)
  refine sum_congr rfl fun ij hij => ?_
  simp only [square,mem_product,mem_Ico] at hij
  simp [totalMixed,show ij.1 ≠ 0 by omega,show ij.2 ≠ 0 by omega,sizeTerm]

private theorem same_chart (s : Slab) (u : ℝ) (K : ℕ) :
    chart s u K same = weight s u K (sameTerm s u) * s.B u^2 := by
  rw [chart_eq,weight,weight]
  apply congrArg (· * s.B u^2)
  refine sum_congr rfl fun ij hij => ?_
  simp only [square,mem_product,mem_Ico] at hij
  simp [same,show ij.1 ≠ 0 by omega,show ij.2 ≠ 0 by omega,sameTerm,falling]

private theorem opp_chart (s : Slab) (u : ℝ) (K : ℕ) :
    chart s u K opp = 2 * weight s u K (mixTerm s u) * s.B u^2 := by
  rw [chart_eq,weight,weight,mul_sum]
  apply congrArg (· * s.B u^2)
  exact sum_congr rfl fun _ _ => by unfold opp mixTerm; ring

private theorem major_cost (s : Slab) (u : ℝ) :
    schedule (s.free u) (fun i j => (max i j : ℕ)) = weight s u 17 (posTerm s u) * s.B u^2 := by
  rw [schedule,weight,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  simp only [square,mem_product,mem_Ico] at hij
  rw [Slab.free,posTerm,mul_assoc _ (s.B u ^ _) (s.B u^2),← pow_add,Nat.sub_add_cancel (by omega)]
  ring

private theorem minor_cost (s : Slab) (u : ℝ) :
    schedule (s.free u) (fun i j => (min i j : ℕ)) = weight s u 17 (negTerm s u) * s.B u^2 := by
  rw [schedule,weight,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  simp only [square,mem_product,mem_Ico] at hij
  rw [Slab.free,negTerm,mul_assoc _ (s.B u ^ _) (s.B u^2),← pow_add,Nat.sub_add_cancel (by omega)]
  ring

-- On a good slab for `u ∈ [0,1)` and `K ≥ 17`, express all three margins on `square K` in
-- physical units.
theorem Rates.Good.chart_budget {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {K : ℕ} (hK : 17 ≤ K) :
    chart s u K totalMixed + margin*s.B u ≤ s.stubs u ∧
    schedule (s.free u) (fun i j => (max i j : ℕ)) +
      s.forceRate u (s.twos u)*chart s u K same + margin*s.dt*s.B u ≤
      (s.drive u (s.stubs u)).yes ∧
    schedule (s.free u) (fun i j => (min i j : ℕ)) +
      s.forceRate u (s.twos u)*chart s u K opp + margin*s.dy*s.B u ≤
      (s.drive u (s.stubs u)).no := by
  have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1,hu.2.le⟩
  have hb := hs.B_pos hu'
  obtain ⟨hy,hn⟩ := hs.drive_target hu'
  rw [size_chart,same_chart,opp_chart,major_cost,minor_cost,hy,hn,(hs.speeds hu').2.2.2]
  have hp := hs.positive hu hK
  have hq := hs.negative hu hK
  rw [pos_weight _ _ hK] at hp
  rw [neg_weight _ _ hK] at hq
  refine ⟨?_,?_,?_⟩
  · unfold Slab.stubs
    linarith only [mul_le_mul_of_nonneg_right (hs.reserve hu hK) hb.le]
  · have he (v : ℝ) : 2*s.Y u*s.dy / s.B u * (v*s.B u^2) = 2*s.Y u*s.dy*v*s.B u := by
      field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hp hb.le]
  · have he (v : ℝ) : 2*s.Y u*s.dy / s.B u * (v*s.B u^2) = 2*s.Y u*s.dy*v*s.B u := by
      field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hq hb.le]

namespace Census

variable {n : ℕ} {x : Census n} {s : Slab} {u R δ ε : ℝ} {K J : ℕ}

/-- Normalised size of a cell in the joint free degree distribution. -/
def freq (x : Census n) (i j : ℕ) := x.average (cell i j)

-- A cell frequency lies between zero and one.
theorem freq_bounds (x : Census n) (i j : ℕ) : x.freq i j ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ x.score (cell i j) := by
    unfold score; exact sum_nonneg fun _ _ => by unfold cell; split <;> norm_num
  have h₁ : x.score (cell i j) ≤ n := calc
    _ ≤ ∑ _v : Fin n, (1:ℝ) := sum_le_sum fun v _ => by unfold cell; split <;> norm_num
    _ = _ := by simp
  exact ⟨div_nonneg h₀ (Nat.cast_nonneg _),div_le_one_of_le₀ h₁ (Nat.cast_nonneg _)⟩

-- For positive population, bound a cell frequency times its exponential weight by the moment
-- allowance.
theorem freq_exp (hn : 0 < (n : ℝ)) (h : x.score (expWeight 2) ≤ R * n) (i j : ℕ) :
    x.freq i j * (2:ℝ)^(i+j) ≤ R := by
  rw [freq,average,div_mul_eq_mul_div,div_le_iff₀ hn]
  apply le_trans _ h
  rw [score,score,sum_mul]
  refine sum_le_sum fun v _ => ?_
  unfold cell expWeight
  split
  · rename_i he; simp [he]
  · simp only [zero_mul]; positivity

/-- A nonnegative test vanishing on pure cells and bounded by squared total degree. -/
structure Quadratic (f : TestFn) : Prop where
  /-- No contribution from the axes. -/
  mixed : Mixed f
  /-- No negative coefficients. -/
  nonneg : ∀ i j, 0 ≤ f i j
  /-- At most quadratic growth. -/
  upper : ∀ i j, f i j ≤ ((i:ℝ)+j)^2

-- All three budget tests satisfy the same growth condition.
theorem budget_tests : Quadratic totalMixed ∧ Quadratic same ∧ Quadratic opp := by
  refine ⟨⟨⟨fun i => by simp [totalMixed],fun j => by simp [totalMixed]⟩,
    fun i j => by unfold totalMixed; split <;> positivity,?_⟩,
    ⟨⟨fun i => by simp [same],fun j => by simp [same]⟩,
    fun i j => by unfold same; split <;> positivity,?_⟩,
    ⟨⟨fun i => by simp [opp],fun j => by simp [opp]⟩,
    fun i j => by unfold opp; positivity,?_⟩⟩
  · intro i j; unfold totalMixed; split
    · positivity
    · rename_i h; exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ i+j)) (by decide)
  · intro i j; unfold same; split
    · positivity
    · have hi : ((i-1:ℕ):ℝ) ≤ i := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hj : ((j-1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  · intro i j; unfold opp; nlinarith [sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]

-- For positive population with bounded exponential moment, use a cutoff beyond which `d²/2^d ≤
-- ε` to bound the omitted part of a quadratic test.
theorem Quadratic.tail {f : TestFn} (hf : Quadratic f) (hn : 0 < (n : ℝ))
    (hr : x.score (expWeight 2) ≤ R * n) (he : 0 < ε)
    (hk : ∀ d ≥ K, (d : ℝ) ^ 2 / 2 ^ d ≤ ε) :
    x.average f ≤ (∑ ij ∈ square K, f ij.1 ij.2 * x.freq ij.1 ij.2) + ε*R := by
  have h (i j : ℕ) : f i j ≤ (∑ ij ∈ square K, f ij.1 ij.2 * cell ij.1 ij.2 i j) +
      ε*expWeight 2 i j := by
    have h₀ : 0 ≤ ∑ ij ∈ square K, f ij.1 ij.2 * cell ij.1 ij.2 i j := by
      exact sum_nonneg fun _ _ => mul_nonneg (hf.nonneg _ _) (by unfold cell; split <;> norm_num)
    have h₁ : 0 ≤ ε*expWeight 2 i j := by unfold expWeight; positivity
    by_cases hmem : (i,j) ∈ square K
    · rw [sum_eq_single_of_mem (i,j) hmem]
      · simpa [cell] using le_add_of_nonneg_right (a := f i j) h₁
      · rintro ⟨a, b⟩ _ hh; simp [cell, Prod.mk.injEq] at *; tauto
    · by_cases hmix : i = 0 ∨ j = 0
      · rcases hmix with rfl|rfl
        · rw [hf.mixed.2]; exact add_nonneg h₀ h₁
        · rw [hf.mixed.1]; exact add_nonneg h₀ h₁
      · simp only [square,mem_product,mem_Ico] at hmem
        have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(i+j))).mp (hk (i+j) (by omega))
        rw [Nat.cast_add] at hh
        exact (hf.upper i j).trans (hh.trans (le_add_of_nonneg_left h₀))
  have hh := sum_le_sum (s := (univ : Finset (Fin n)))
    fun v _ => h (x.d v true) (x.d v false)
  rw [sum_add_distrib,sum_comm,← mul_sum] at hh
  rw [average,div_le_iff₀ hn,add_mul,sum_mul]
  have heq (ij : ℕ × ℕ) : f ij.1 ij.2 * x.freq ij.1 ij.2 * n =
      ∑ v, f ij.1 ij.2 * cell ij.1 ij.2 (x.d v true) (x.d v false) := by
    rw [freq,average,score,mul_assoc,div_mul_cancel₀ _ hn.ne',mul_sum]
  simp_rw [heq]
  exact hh.trans (add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr he.le))

end Census

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
