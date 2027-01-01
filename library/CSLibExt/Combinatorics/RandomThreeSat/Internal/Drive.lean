/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Fluid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial drift field for a slab

Scale the requested rates of true and false tokens by the squared ratio of empirical to
reference position density. For positive population and empirical density this cancels the
empirical denominators in the forcing terms, leaving polynomial expressions in the densities.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Census Rates Occupancy

namespace Census

/-- Empirical number of binary clauses per variable. -/
def binary {n : ℕ} (x : Census n) : ℝ := (x.a : ℝ) / n

/-- Empirical number of ternary clauses per variable. -/
def ternary {n : ℕ} (x : Census n) : ℝ := (x.b : ℝ) / n

/-- Number of remaining positions per variable. -/
def density {n : ℕ} (x : Census n) : ℝ := (x.mass : ℝ) / n

/-- Average of a degree test, per original variable. -/
def average {n : ℕ} (x : Census n) (f : TestFn) := x.score f / n

-- At a quiet census the density splits into the two clause contributions.
theorem Quiet.density_eq {n : ℕ} {x : Census n} (h : x.Quiet) :
    x.density = 2*x.binary + 3*x.ternary := by
  simp only [density,mass,h.2,binary,ternary,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]
  ring

end Census

namespace Rates.Slab

variable (s : Slab)

/-- Coefficient multiplying the squared empirical density in the positive quota. -/
def yesCoeff (u : ℝ) := q * s.B u * s.dt / (s.stubs u)^2

/-- Coefficient multiplying the squared empirical density in the negative quota. -/
def noCoeff (u : ℝ) := q * s.B u * s.dy / (s.stubs u)^2

/-- The adjusted quotas used for each free action. -/
def drive (u d : ℝ) : Quotas := ⟨s.yesCoeff u * d^2,s.noCoeff u * d^2⟩

/-- Rate per occurrence of removals through retired clauses. -/
def eraseRate (u a b : ℝ) := s.yesCoeff u * (2*a + 6*b)

/-- Rate per occurrence of removals through unit clauses. -/
def forceRate (u a : ℝ) := s.noCoeff u * (2*a)

/-- Change of the binary count in terms of clause densities. -/
def twoRate (u a b d : ℝ) := d * (s.noCoeff u * (3*b-2*a) - s.yesCoeff u * (2*a))

/-- Change of the ternary count in terms of clause densities. -/
def threeRate (u b d : ℝ) := -d * (s.yesCoeff u + s.noCoeff u) * (3*b)

/-- Reference binary clause density derivative for a good slab. -/
def v₂ (u : ℝ) := q * ((s.A u - s.Y u)^2 * s.dy -
  2*(s.A u - s.Y u)*(s.dt+s.dy)*s.Y u)

/-- Reference ternary clause density derivative for a good slab. -/
def v₃ (u : ℝ) := -q * (s.A u - s.Y u)^2 * (s.dt+s.dy)

variable {s} {u : ℝ} {n : ℕ} {x : Census n}

-- At positive population and empirical density the rescaling cancels the denominators in the two
-- clause velocities.
theorem drive_eq (s : Slab) (u : ℝ) (hn : 0 < (n : ℝ)) (hd : 0 < x.density) :
    let Q := s.drive u x.density
    Q.two x = s.twoRate u x.binary x.ternary x.density ∧
    Q.three x = s.threeRate u x.ternary x.density ∧
    Q.extra x / x.density = s.eraseRate u x.binary x.ternary ∧
    Q.units x / x.density = s.forceRate u x.binary := by
  have hm : 0 < (x.mass:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hn).mp hd
  simp only [Quotas.two,Quotas.three,Quotas.extra,Quotas.units,drive,eraseRate,forceRate,
    twoRate,threeRate,density,binary,ternary]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

-- Residual token budgets at positive population and empirical density.
theorem drive_budget (s : Slab) (u : ℝ) (hn : 0 < (n : ℝ)) (hd : 0 < x.density) :
    let Q := s.drive u x.density
    Q.pos x = Q.yes - s.forceRate u x.binary*x.average same ∧
    Q.neg x = Q.no - s.forceRate u x.binary*x.average opp := by
  have he := (drive_eq s u hn hd).2.2.2
  simp only [Quotas.pos,Quotas.neg,← he,average,density]
  have hm : 0 < (x.mass:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hn).mp hd
  constructor <;> field_simp

-- Empirical degree flow at positive population and density for an arbitrary test.
theorem drive_degrees (s : Slab) (u : ℝ) (hn : 0 < (n : ℝ)) (hd : 0 < x.density) (f : TestFn) :
    (s.drive u x.density).degrees x f = s.eraseRate u x.binary x.ternary * x.average (transfer f) -
      s.forceRate u x.binary * x.average (removal f) := by
  obtain ⟨_,_,he,hf⟩ := drive_eq s u hn hd
  rw [← he,← hf]
  have hm : 0 < (x.mass:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hn).mp hd
  simp only [Quotas.degrees,average,density]
  field_simp

end Rates.Slab

namespace Rates.Good

variable {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
include hs

-- Derivative of the reference binary clause density on a good slab.
theorem deriv_twos (u : ℝ) : HasDerivAt s.twos (s.v₂ u) u := by
  have h := (hs.hasDerivAt_A u).sub (hs.hasDerivAt_Y u)
  convert (((h.pow 2).mul (hs.hasDerivAt_Y u)).const_mul q) using 1
  · ext z; simp only [Slab.twos,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]; ring
  · simp only [Slab.v₂,Pi.pow_apply,Pi.sub_apply]; ring

-- Derivative of the reference ternary clause density on a good slab.
theorem deriv_threes (u : ℝ) : HasDerivAt s.threes (s.v₃ u) u := by
  have h := (hs.hasDerivAt_A u).sub (hs.hasDerivAt_Y u)
  convert ((h.pow 3).const_mul (q/3)) using 1
  · rfl
  · simp only [Slab.v₃,Pi.sub_apply]; ring

include hu

-- On a good slab at `u ∈ [0,1]`, the reference density reproduces the certified quotas.
theorem drive_target : (s.drive u (s.stubs u)).yes = q * s.B u * s.dt ∧
    (s.drive u (s.stubs u)).no = q * s.B u * s.dy :=
  ⟨div_mul_cancel₀ _ (pow_ne_zero 2 (hs.stubs_pos hu).ne'),
    div_mul_cancel₀ _ (pow_ne_zero 2 (hs.stubs_pos hu).ne')⟩

-- On a good slab at `u ∈ [0,1]`, identify the nominal clause velocities and degree transport
-- rates.
theorem speeds :
    s.twoRate u (s.twos u) (s.threes u) (s.stubs u) = s.v₂ u ∧
    s.threeRate u (s.threes u) (s.stubs u) = s.v₃ u ∧
    s.eraseRate u (s.twos u) (s.threes u) = 2*s.A u*s.dt/s.B u ∧
    s.forceRate u (s.twos u) = 2*s.Y u*s.dy/s.B u := by
  have hx := sub_pos.mpr (hs.Y_lt_A hu)
  have hy := add_pos_of_pos_of_nonneg (hs.A_pos hu) (s.Y_nonneg hu)
  have hq := q_pos
  simp only [Slab.twoRate,Slab.threeRate,Slab.eraseRate,Slab.forceRate,Slab.yesCoeff,
    Slab.noCoeff,Slab.v₂,Slab.v₃,Slab.twos,Slab.threes,Slab.stubs,Slab.B]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

end Rates.Good

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
