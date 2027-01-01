/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Robust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of one joint-degree cell
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Census Occupancy Rates

namespace Census

variable {n : ℕ} {x : Census n}

/-- Degree-weighted inflow to one cell of a distribution. -/
def incoming (f : TestFn) (i j : ℕ) : ℝ :=
  ((i+1:ℕ):ℝ)*f (i+1) j + ((j+1:ℕ):ℝ)*f i (j+1)

private theorem transfer_cell (i j a b : ℕ) :
    transfer (cell i j) a b =
      (((i+1:ℕ):ℝ)*cell (i+1) j a b + ((j+1:ℕ):ℝ)*cell i (j+1) a b) -
      ((i:ℝ)+j)*cell i j a b := by
  have h₁ : (a:ℝ)*cell i j (a-1) b = ((i+1:ℕ):ℝ)*cell (i+1) j a b := by
    cases a with
    | zero => simp [cell]
    | succ a =>
      by_cases h : a = i
      · subst a; simp [cell]
      · simp [cell,h]
  have h₂ : (b:ℝ)*cell i j a (b-1) = ((j+1:ℕ):ℝ)*cell i (j+1) a b := by
    cases b with
    | zero => simp [cell]
    | succ b =>
      by_cases h : b = j
      · subst b; simp [cell]
      · simp [cell,h]
  have h₃ : ((a:ℝ)+b)*cell i j a b = ((i:ℝ)+j)*cell i j a b := by
    simp only [cell]; split
    · rename_i h; rw [h.1,h.2]
    · simp
  unfold transfer; linarith only [h₁,h₂,h₃]

-- Summed transfer is the incoming degree mass minus the outgoing degree mass.
private theorem cell_transfer (x : Census n) (i j : ℕ) :
    x.average (transfer (cell i j)) = incoming x.freq i j - removal x.freq i j := by
  simp only [incoming,removal,freq,average,score,transfer_cell,sum_sub_distrib,
    sum_add_distrib,← mul_sum,sub_div,add_div,mul_div_assoc]

-- Removing a whole variable only subtracts the outgoing degree mass.
private theorem cell_removal (x : Census n) (i j : ℕ) :
    x.average (removal (cell i j)) = removal x.freq i j := by
  have h (a b) : removal (cell i j) a b = ((i:ℝ)+j)*cell i j a b := by
    unfold removal cell; split
    · rename_i h; rw [h.1,h.2]
    · simp
  simp only [average,score,h,← mul_sum,mul_div_assoc]; rfl

-- On a mixed cell (`i,j ≥ 1`), applying the free schedule to its indicator recovers its rate.
theorem cell_schedule (s : Slab) (u : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    schedule (s.free u) (cell i j) = s.free u i j := by
  unfold schedule
  by_cases h : (i,j) ∈ square 17
  · rw [sum_eq_single_of_mem _ h]
    · simp [cell]
    · rintro ⟨a,b⟩ _ hn
      have hh : ¬(a = i ∧ b = j) := by simpa only [ne_eq,Prod.mk.injEq] using hn
      simp [cell,hh]
  · have hh : 16 < max i j := by simp only [square,mem_product,mem_Ico] at h; omega
    rw [Slab.free,Slab.R,ite_eq_left hh,zero_mul]
    refine sum_eq_zero fun ij hij => ?_
    have hn : ¬(ij.1 = i ∧ ij.2 = j) := fun e => h ((show ij = (i,j) from Prod.ext e.1 e.2) ▸ hij)
    simp [cell,hn]

end Census

/-- Lower derivative estimate for a cell bound on the unit interval of a good slab. -/
def Rates.Slab.cellRate (s : Slab) (u : ℝ) (i j : ℕ) : ℝ :=
  s.eraseRate u (s.twos u) (s.threes u) *
    (incoming (s.bound u) i j - removal (s.bound u) i j) -
  s.forceRate u (s.twos u) * removal (s.bound u) i j - s.free u i j

-- On a good slab for `u ∈ [0,1]`, the derivative of the cell bound dominates `cellRate`.
theorem Rates.Good.cell_rate {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) : ∃ d : ℝ, HasDerivAt (fun v => s.bound v i j) d u ∧ s.cellRate u i j ≤ d := by
  obtain ⟨d,hd,h⟩ := hs.bound_deriv hu i j
  refine ⟨d,hd,?_⟩
  obtain ⟨_,_,he,hf⟩ := hs.speeds hu
  rw [Slab.cellRate,he,hf,incoming,removal]
  have hb := hs.B_pos hu
  rw [Nat.cast_add i j] at h
  field_simp
  linarith only [h]

namespace Region

variable {n K : ℕ} {x : Census n} {s : Slab} {u R b H r : ℝ}
variable (h : Region s R b H K u r x)
include h

private theorem weighted (i j : ℕ) : removal x.freq i j ≤ H := by
  rw [← cell_removal,Census.average,div_le_iff₀ h.tube.pop]
  refine le_trans ?_ (h.bounds.second _ h.tube.moment)
  unfold score
  refine sum_le_sum fun v _ => ?_
  unfold removal cell
  split
  · simp only [mul_one]
    rcases Nat.eq_zero_or_pos (x.d v true + x.d v false) with he|he
    · simp [show x.d v true = 0 by omega,show x.d v false = 0 by omega]
    · exact le_self_pow₀ (by exact_mod_cast he) (by decide)
  · rw [mul_zero]; positivity

private theorem flux_bounds (i j : ℕ) :
    |incoming x.freq i j - removal x.freq i j| ≤ 3*H ∧ |removal x.freq i j| ≤ H := by
  have hn (i j) := (x.freq_bounds i j).1
  have ho : 0 ≤ removal x.freq i j := mul_nonneg (by positivity) (hn i j)
  have hin : 0 ≤ incoming x.freq i j := add_nonneg (mul_nonneg (by positivity) (hn _ _))
    (mul_nonneg (by positivity) (hn _ _))
  have hu : incoming x.freq i j ≤ 2*H := by
    have ha := h.weighted (i+1) j
    have hb := h.weighted i (j+1)
    unfold incoming
    unfold removal at ha hb
    linarith only [ha,hb,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hn (i+1) j),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hn i (j+1))]
  have hv := h.weighted i j
  rw [abs_of_nonneg ho,abs_le]
  exact ⟨⟨by linarith [h.pos],by linarith [h.pos]⟩,hv⟩

private theorem changed_rate (i j : ℕ) :
    (s.drive u x.density).degrees x (cell i j) ≤
      s.eraseRate u (s.twos u) (s.threes u) * (incoming x.freq i j - removal x.freq i j) -
        s.forceRate u (s.twos u) * removal x.freq i j + 26*H^2*r := by
  rw [s.drive_degrees u h.tube.pop h.density_pos,cell_transfer,cell_removal]
  obtain ⟨ha,hb⟩ := h.flux_bounds i j
  obtain ⟨he,hf⟩ := h.rate_change
  have hr := h.nonneg
  have hp := h.pos
  have h₁ := mul_le_mul he ha (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hf hb (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at h₁ h₂
  linarith only [h₁,h₂]

-- In the region, use the lower bound on this cell and upper bounds on both neighbours with
-- `(i+j+1)*t ≤ a ≤ r` and `a,t ≥ 0` to cancel the degree factor.
theorem cell_velocity {i j : ℕ} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : a ≤ r)
    (hsmall : ((i : ℝ) + j + 1) * t ≤ a)
    (hm : s.bound u i j + a - t ≤ x.freq i j)
    (hi : x.freq (i + 1) j ≤ s.bound u (i + 1) j + a + t)
    (hj : x.freq i (j + 1) ≤ s.bound u i (j + 1) + a + t) :
    (s.drive u x.density).degrees x (cell i j) - s.free u i j ≤ s.cellRate u i j + 34*H^2*r := by
  have hp := h.pos
  have hout : removal (s.bound u) i j ≤ removal x.freq i j := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hm,hsmall,mul_nonneg (show 0 ≤ (i:ℝ)+j by positivity) ht]
  have hin : (incoming x.freq i j - removal x.freq i j) -
      (incoming (s.bound u) i j - removal (s.bound u) i j) ≤ 4*a := by
    unfold incoming removal
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (i:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hj (show 0 ≤ (j:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (i:ℝ)+j by positivity),hsmall]
  have he := mul_le_mul_of_nonneg_left hin h.rates.1.1
  have hf := mul_le_mul_of_nonneg_left hout h.rates.2.1
  have hg := mul_le_mul h.rates.1.2 hr ha (by positivity)
  unfold Slab.cellRate
  linarith only [he,hf,hg,h.changed_rate i j]

end Region

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
