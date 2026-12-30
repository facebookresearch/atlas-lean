/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbing the polynomial drift field
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Filter Topology Occupancy Rates Census Finset

variable {n : ℕ} {x : Census n} {s : Slab} {R r u H b : ℝ} {K : ℕ}

/-- The hypotheses used for the polynomial perturbation estimates. -/
structure Region (s : Slab) (R b H : ℝ) (K : ℕ) (u r : ℝ) (x : Census n) : Prop where
  /-- A validated reference profile. -/
  good : Good s
  /-- Bounds on its masses and coefficients. -/
  bounds : Bounds s R b H
  /-- Empirical distribution in the tube. -/
  tube : Tube s R K u r x
  /-- Small radius. -/
  small : r ≤ 1
  /-- Enough room for the mass discrepancy. -/
  limit : 5*r ≤ b

namespace Region

variable (h : Region s R b H K u r x)
include h

-- In the specified region, the tube radius is nonnegative.
theorem nonneg : 0 ≤ r := (abs_nonneg _).trans h.tube.binary

-- Region membership gives a time in `[0,1]`.
theorem time : u ∈ Set.Icc (0:ℝ) 1 := ⟨h.tube.time.1,h.tube.time.2.le⟩

-- In the specified region, the common upper bound is positive.
theorem pos : 0 < H := by linarith [h.bounds.large]

-- In the specified region the empirical density belongs to `[b,H]`.
theorem density : b ≤ x.density ∧ x.density ≤ H := by
  have he := abs_le.mp h.tube.mass
  constructor <;> linarith only [he,h.bounds.low _ h.time,h.bounds.high _ h.time,h.limit,h.small]

-- Positive empirical position density.
theorem density_pos : 0 < x.density := h.bounds.pos.trans_le h.density.1

-- Basic bounds for the two rescaling coefficients.
theorem coeffs : s.yesCoeff u ∈ Set.Icc (0:ℝ) H ∧ s.noCoeff u ∈ Set.Icc (0:ℝ) H := by
  have ht := h.good.dt_pos
  have hw := h.good.dy_pos
  have hb := h.good.B_pos h.time
  have hq := q_pos
  exact ⟨⟨by unfold Slab.yesCoeff; positivity,h.bounds.yes _ h.time⟩,
    ⟨by unfold Slab.noCoeff; positivity,h.bounds.no _ h.time⟩⟩

-- Bounds on the nominal slot proportions.
private theorem reference : 0 ≤ s.twos u ∧ 0 ≤ s.threes u ∧ s.stubs u ≤ H := by
  have ht := s.Y_nonneg h.time
  have hy := sub_pos.mpr (h.good.Y_lt_A h.time)
  have hq := q_pos
  exact ⟨by unfold Slab.twos; positivity,by unfold Slab.threes; positivity,
    by linarith [h.bounds.high _ h.time]⟩

-- Uniform bound on the reference transfer rates.
theorem rates : s.eraseRate u (s.twos u) (s.threes u) ∈ Set.Icc (0:ℝ) (2*H^2) ∧
    s.forceRate u (s.twos u) ∈ Set.Icc (0:ℝ) (2*H^2) := by
  obtain ⟨ha,hc,hd⟩ := h.reference
  have he := s.stubs_eq u
  have hH := h.pos
  obtain ⟨⟨hp,hp'⟩,⟨hn,hn'⟩⟩ := h.coeffs
  unfold Slab.eraseRate Slab.forceRate
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩
  · linarith only [mul_le_mul hp' (show 2*s.twos u + 6*s.threes u ≤ 2*H by linarith)
      (by positivity) hH.le]
  · linarith only [mul_le_mul hn' (show 2*s.twos u ≤ 2*H by linarith) (by positivity) hH.le]

-- Perturbations of the two rates entering the degree transport.
theorem rate_change :
    |s.eraseRate u x.binary x.ternary - s.eraseRate u (s.twos u) (s.threes u)| ≤ 8*H*r ∧
    |s.forceRate u x.binary - s.forceRate u (s.twos u)| ≤ 2*H*r := by
  have ha := abs_le.mp h.tube.binary
  have hc := abs_le.mp h.tube.ternary
  have he := h.nonneg
  unfold Slab.eraseRate Slab.forceRate
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg h.coeffs.1.1,abs_of_nonneg h.coeffs.2.1]
  constructor
  · rw [mul_right_comm (8:ℝ),mul_comm _ H]; apply mul_le_mul h.coeffs.1.2 _ (abs_nonneg _) h.pos.le
    rw [abs_le]; constructor <;> linarith
  · rw [mul_right_comm (2:ℝ),mul_comm _ H]; apply mul_le_mul h.coeffs.2.2 _ (abs_nonneg _) h.pos.le
    rw [abs_le]; constructor <;> linarith

-- Both the linear and constant parts of a clause-size transition change little.
private theorem product_change {v w : ℝ} (hv : |v - w| ≤ 5 * r) (hw : |w| ≤ H) :
    |x.density*v - s.stubs u*w| ≤ 10*H*r := by
  have hd := h.density_pos
  have hH := h.pos
  have hr := h.nonneg
  have h₁ := mul_le_mul h.density.2 hv (abs_nonneg _) hH.le
  have h₂ := mul_le_mul h.tube.mass hw (abs_nonneg _) (by positivity)
  rw [show x.density*v - s.stubs u*w = x.density*(v-w)+(x.density-s.stubs u)*w by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hd]
  linarith only [h₁,h₂]

-- In the region, bound the change of a quadratic quota with coefficient in `[0,H]`.
theorem quota_change (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) H) :
    |c*x.density^2 - c*s.stubs u^2| ≤ 10*H^2*r := by
  have hu := h.product_change h.tube.mass
    (by rw [abs_of_pos (h.good.stubs_pos h.time)]; exact h.reference.2.2)
  rw [← mul_sub,abs_mul,abs_of_nonneg hc.1,sq,sq (s.stubs u)]
  linarith only [mul_le_mul hc.2 hu (abs_nonneg _) h.pos.le]

-- In the region both velocity errors are bounded by `20*H²*r`.
theorem velocity :
    |(s.drive u x.density).two x - s.v₂ u| ≤ 20*H^2*r ∧
    |(s.drive u x.density).three x - s.v₃ u| ≤ 20*H^2*r := by
  have ha := abs_le.mp h.tube.binary
  have hc := abs_le.mp h.tube.ternary
  obtain ⟨h₁,h₂,h₃⟩ := h.reference
  rw [Slab.stubs_eq] at h₃
  have hr := h.nonneg
  have hp := h.pos
  have diff (v w c : ℝ) (hv : |v-w| ≤ 5*r) (hw : |w| ≤ H) (hc : c ∈ Set.Icc (0:ℝ) H) :
      |c*(x.density*v - s.stubs u*w)| ≤ 10*H^2*r := by
    rw [abs_mul,abs_of_nonneg hc.1]
    linarith only [mul_le_mul hc.2 (h.product_change hv hw) (abs_nonneg _) hp.le]
  obtain ⟨he,hf,_⟩ := Slab.drive_eq s u h.tube.pop h.density_pos
  obtain ⟨he',hf',_⟩ := h.good.speeds h.time
  rw [he,hf,← he',← hf',Slab.twoRate,Slab.twoRate,Slab.threeRate,Slab.threeRate]
  have hd := diff (3*x.ternary-2*x.binary) (3*s.threes u-2*s.twos u) _
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) h.coeffs.2
  have hfo := diff (2*x.binary) (2*s.twos u) _ (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) h.coeffs.1
  have hto (c : ℝ) (he : c ∈ Set.Icc (0:ℝ) H) := diff (3*x.ternary) (3*s.threes u) c
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) he
  constructor
  · rw [abs_le]; constructor <;> linarith only [abs_le.mp hd,abs_le.mp hfo]
  · rw [abs_le]; constructor <;>
      linarith only [abs_le.mp (hto _ h.coeffs.1),abs_le.mp (hto _ h.coeffs.2)]

-- In the region every quadratic test has empirical average in `[0,H]`.
theorem average {f : TestFn} (hf : Quadratic f) : x.average f ∈ Set.Icc (0:ℝ) H := by
  rw [Census.average,Set.mem_Icc,div_le_iff₀ h.tube.pop]
  exact ⟨div_nonneg (sum_nonneg fun _ _ => hf.nonneg _ _) h.tube.pop.le,
    (sum_le_sum fun _ _ => hf.upper _ _).trans (h.bounds.second _ h.tube.moment)⟩

end Region

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
