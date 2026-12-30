/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the affine equations inside a small neighbourhood
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Filter Topology Occupancy

variable {N : ℕ → ℕ} {Y X : ∀ k, Census (N k)} {s : Scale} {M m : ℝ}

namespace Nearby

variable (h : Nearby s m M N Y X)
include h

-- Alignment of normalised binary counts along nearby sequences.
theorem binary : Aligned (fun k => ((X k).a:ℝ)/N k) (fun k => ((Y k).a:ℝ)/N k) := by
  apply h.linear (B := M) (C := 1)
  · intro k; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (Nat.cast_le.mpr (by unfold mass; omega)) (h.core k).upper
  · intro k; rw [one_mul]
    exact (h.near k).1.spent_bounds.1.trans (((h.near k).bounds (h.quiet k)).1.trans
      (le_add_of_nonneg_right zero_le_one))

-- Alignment of normalised ternary counts along nearby sequences.
private theorem ternary : Aligned (fun k => ((X k).b:ℝ)/N k) (fun k => ((Y k).b:ℝ)/N k) := by
  apply h.linear (B := M) (C := 1)
  · intro k; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (Nat.cast_le.mpr (by unfold mass; omega)) (h.core k).upper
  · intro k; rw [one_mul]
    exact (h.near k).1.spent_bounds.2.1.trans (((h.near k).bounds (h.quiet k)).1.trans
      (le_add_of_nonneg_right zero_le_one))

-- Alignment of position densities along nearby sequences.
theorem positions : Aligned (fun k => ((X k).mass:ℝ)/N k) (fun k => ((Y k).mass:ℝ)/N k) := by
  apply h.linear (B := M) (C := 6)
  · intro k; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (h.core k).upper
  · intro k; exact ((h.near k).bounds (h.quiet k)).2.2.2.trans (le_add_of_nonneg_right zero_le_one)

-- Along nearby sequences, the normalised supply after triggering and the position density at the
-- centre are aligned.
theorem available : Aligned (fun k => ((X k).trigger.supply:ℝ)/N k)
    (fun k => ((Y k).mass:ℝ)/N k) := by
  apply h.linear (B := M) (C := 6)
  · intro k; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (h.core k).upper
  · intro k
    have hb := (h.near k).2.1.1
    have hh := abs_le.mp ((h.near k).bounds (h.quiet k)).2.2.2
    rw [hb] at hh
    have he : (X k).trigger.supply ≤ (X k).supply ∧ (X k).supply ≤ (X k).trigger.supply + 1 := by
      simp only [trigger,supply,waiting,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]; omega
    have h₁ : ((X k).trigger.supply:ℝ) ≤ (X k).supply := by exact_mod_cast he.1
    have h₂ : ((X k).supply:ℝ) ≤ (X k).trigger.supply + 1 := by exact_mod_cast he.2
    rw [abs_le]; constructor <;> linarith

private theorem negligible {a : ℕ → ℕ} (ha : ∀ k, (a k : ℝ) ≤ (Y k).separation (X k)) :
    Aligned (fun k => (a k:ℝ)/N k) (fun _ => 0) := by
  refine ⟨0,?_,tendsto_const_nhds⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (small_separation h.grows h.near) (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun k => div_le_div_of_nonneg_right (ha k) (Nat.cast_nonneg _))

-- Retired slots have vanishing relative size.
private theorem trash : Aligned (fun k => ((X k).trash:ℝ)/N k) (fun _ => 0) :=
  h.negligible fun k => ((h.near k).bounds (h.quiet k)).2.2.1

-- Along nearby sequences the waiting count after triggering, divided by population, tends to
-- zero.
theorem pending : Aligned (fun k => ((X k).trigger.waiting:ℝ)/N k) (fun _ => 0) := by
  apply h.negligible
  intro k
  refine le_trans ?_ ((h.near k).bounds (h.quiet k)).2.1
  norm_cast
  simp only [trigger,waiting,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]; omega

-- Along nearby sequences, normalised free volume and position density at the centre are aligned.
private theorem labels : Aligned (fun k => (X k).volume / N k) (fun k => ((Y k).mass:ℝ)/N k) := by
  have hw := h.negligible (a := fun k => (X k).waiting)
    (fun k => ((h.near k).bounds (h.quiet k)).2.1)
  apply (h.positions.sub hw).congr (Eventually.of_forall fun k => ?_)
    (Eventually.of_forall fun k => by simp)
  rw [(h.near k).2.1.1,supply_real,div_sub_div_same,add_sub_cancel_left]

-- Alignment of normalised same-sign pair counts along nearby sequences.
private theorem same_limit :
    Aligned (fun k => (X k).score same / N k) (fun k => (Y k).score same / N k) := by
  apply h.score (B := 1) (f := fun _ => same) zero_lt_one
  intro k i j
  unfold same
  split
  · rw [abs_zero]; positivity
  rw [abs_of_nonneg (by positivity)]
  have hi : ((i-1:ℕ):ℝ) ≤ i := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hj : ((j-1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
  nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]

-- Alignment of normalised opposite-sign pair counts along nearby sequences.
theorem opp_limit : Aligned (fun k => (X k).score opp / N k) (fun k => (Y k).score opp / N k) := by
  apply h.score (B := 1) (f := fun _ => opp) zero_lt_one
  intro k i j
  unfold opp; rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]

variable {F : ℕ → Toll} (hb : ∀ k, (F k).Bounded s.B)
include hb

-- Removal scores of a varying but uniformly bounded test are stable.
private theorem remove_limit : Aligned (fun k => (X k).score (removal (F k).test) / N k)
    (fun k => (Y k).score (removal (F k).test) / N k) := by
  have hB := zero_lt_one.trans_le (hb 0).pos
  apply h.score (f := fun k => removal (F k).test) hB
  intro k i j
  unfold removal
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+j)]
  have hh : (i:ℝ)+j ≤ ((i:ℝ)+j)^2 := by
    rcases Nat.eq_zero_or_pos (i+j) with he|he
    · simp [show i = 0 by omega,show j = 0 by omega]
    · exact le_self_pow₀ (by exact_mod_cast he) (by decide)
  rw [mul_comm s.B]
  exact mul_le_mul hh ((hb k).test _ _) (abs_nonneg _) (sq_nonneg _)

-- Transfer scores of a varying but uniformly bounded test are stable.
private theorem transfer_limit : Aligned (fun k => (X k).score (transfer (F k).test) / N k)
    (fun k => (Y k).score (transfer (F k).test) / N k) := by
  have hB := zero_lt_one.trans_le (hb 0).pos
  apply h.score (f := fun k => transfer (F k).test) (show 0 < 2*s.B by positivity)
  intro k i j
  have hh : (i:ℝ)+j ≤ ((i:ℝ)+j)^2 := by
    rcases Nat.eq_zero_or_pos (i+j) with he|he
    · simp [show i = 0 by omega,show j = 0 by omega]
    · exact le_self_pow₀ (by exact_mod_cast he) (by decide)
  have hd (a b : ℕ) : |(F k).test a b - (F k).test i j| ≤ s.B+s.B :=
    (abs_sub _ _).trans (add_le_add ((hb k).test a b) ((hb k).test i j))
  unfold transfer
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  linarith only [mul_le_mul_of_nonneg_left (hd (i-1) j) (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left (hd i (j-1)) (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hh hB.le]

omit h hb in
private theorem zero_cost {f g : ℕ → ℝ} (hfg : Aligned f g) (he : ∀ k, g k = 0) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  obtain ⟨z,hf,hg⟩ := hfg
  have hh : z = 0 := tendsto_nhds_unique hg (by simp only [funext he]; exact tendsto_const_nhds)
  exact hh ▸ hf

open Classical in
-- For uniformly bounded tests, equilibrium at each centre gives a vanishing normalised residual
-- along nearby sequences.
theorem residual_zero (he : ∀ k, (Y k).Equilibrium (F k)) (p : Phase) :
    Tendsto (fun k => residual (F k) (X k) p / (if p = .neg then (N k:ℝ)^2 else (N k:ℝ)))
      (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  have ha := (Aligned.const 2).mul h.binary
  have hc := (Aligned.const 3).mul h.ternary
  have h₂ := Aligned.bounded (f := fun k => (F k).two) (fun k => (hb k).two)
  have h₃ := Aligned.bounded (f := fun k => (F k).three) (fun k => (hb k).three)
  have hg := Aligned.bounded (f := fun k => (F k).good) (fun k => (hb k).good)
  have hn := Aligned.bounded (f := fun k => (F k).bad) (fun k => (hb k).bad)
  have hd := Aligned.bounded (f := fun k => (F k).dust) (fun k => (hb k).dust)
  cases p with
  | neg =>
    have ht := ((hc.mul h.available).mul ((h₂.sub h₃).sub hn)).add
      (ha.mul ((((h.labels.mul (h₂.neg.sub hn)).add (h.same_limit.mul hg)).add
        (h.opp_limit.mul hn)).sub (h.remove_limit hb)))
    apply Tendsto.congr' _ (zero_cost ht ?_)
    · exact Eventually.of_forall fun k => by simp only [residual,↓reduceIte]; ring
    · intro k
      have hm : ((Y k).mass:ℝ) = 2*(Y k).a+3*(Y k).b := by simp [mass,(h.quiet k).2]
      have hh := (he k).bad
      rw [hm] at hh ⊢
      linear_combination -hh / (N k:ℝ)^2
  | pos =>
    have ht := ((h.trash.mul (hg.neg.sub hd)).add
      (hc.mul ((((Aligned.const 2).mul hd).sub h₃).sub hg))).add (ha.mul ((hd.sub h₂).sub hg))
    apply Tendsto.congr' _ (zero_cost ht ?_)
    · exact Eventually.of_forall fun k => by simp [residual]; ring
    · intro k
      have hm : ((Y k).mass:ℝ) = 2*(Y k).a+3*(Y k).b := by simp [mass,(h.quiet k).2]
      have hh := (he k).good
      rw [hm] at hh
      linear_combination -hh / (N k:ℝ)
  | dust =>
    have ht := (h.transfer_limit hb).sub (h.labels.mul hd)
    apply Tendsto.congr' _ (zero_cost ht ?_)
    · exact Eventually.of_forall fun k => by simp [residual]; ring
    · intro k; rw [← (he k).dust]; ring

end Nearby

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
