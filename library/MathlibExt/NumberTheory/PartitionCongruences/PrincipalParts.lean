/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.ElevenCurve
import Mathlib.Tactic

/-!
# Descent on the pole order

Multiplication by a fixed power of the level clears the denominators
in a principal part. Terms tending to finite limits can be ignored.
After subtraction of the highest basis term, the leading coefficient
vanishes and the same denominator bound works at the next order.
-/

open UpperHalfPlane Filter PowerSeries Finset
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Topology

namespace MathlibExt.PartitionCongruences

/-- First allowed positive pole order, skipping one at eleven. -/
@[expose] public def start (p : ℕ) : ℕ := if p = 11 then 2 else 1

/-- The period in pole order at levels five, seven and eleven. -/
@[expose] public def width (p : ℕ) : ℕ := if p = 11 then 5 else 1

/-- Fourier degree as a function of pole order. At eleven the last two
degrees of each block are exchanged. -/
@[expose] public def degree (p m : ℕ) : ℕ :=
  if p = 11 then
    if m % 5 = 0 then m else if m % 5 = 1 then m - 2 else m - 1
  else m

/-- Denominator exponent at the second cusp for a given pole order. -/
@[expose] public def cost (p m : ℕ) : ℕ :=
  if p = 11 then 6 * (m / 5) + (if m % 5 = 1 then 0 else m % 5)
  else if p = 5 then 3 * m else 2 * m

/-- Basis functions indexed by pole order with the specified Fourier
and Fricke data. The term at zero is constant one. Multiplication by
the term at the period advances every allowed positive index by one period. -/
public structure Family (S : Subring ℂ) (p : ℕ) (F : ℕ → ℍ → ℂ) (A : ℕ → ℂ⟦X⟧) : Prop where
  zero : F 0 = 1
  initial : A 0 = 1
  basis : ∀ m, start p ≤ m → Pole S p (degree p m) m (cost p m) (F m) (A m)
  period : ∀ m, start p ≤ m → F (m + width p) = F m * F (width p)

variable {p d m n : ℕ} {S : Subring ℂ} {f g : ℍ → ℂ} {a : ℂ⟦X⟧}
  {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}

/-- Allowed positive pole orders have positive Fourier degree. -/
public theorem degree_pos (h : start p ≤ m) : 0 < degree p m := by
  unfold start at h
  unfold degree
  split_ifs at * <;> omega

/-- Different allowed pole orders have different leading Fourier degrees. -/
public theorem degree_inj (hm : start p ≤ m) (hn : start p ≤ n)
    (he : degree p m = degree p n) : m = n := by
  unfold start at hm hn
  unfold degree at he
  split_ifs at * <;> omega

/-- A function with prescribed pole data and positive Fourier degree tends to zero at infinity. -/
public theorem Pole.limit (hf : Pole S p n m d f a) (hn : 0 < n) :
    Tendsto f atImInfty (𝓝 0) := by
  have h := hf.fourier.limit
  obtain ⟨_, _, _, rfl⟩ := hf.pivot
  simpa [hn.ne'] using h

/-- After the Fricke substitution and multiplication by `p^d`, the
difference from an `S`-series divided by `q^m` tends to a finite limit. -/
@[expose] public def Principal (S : Subring ℂ) (p d m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ a ∈ seriesOver S, ∃ g, HasQSeries a g ∧ ∃ b,
    Tendsto (fun z ↦ (p : ℂ) ^ d * f (frickeArg p z) - g z / seriesParam z ^ m)
      atImInfty (𝓝 b)

/-- Exact pole data imply the corresponding principal part bound. -/
public theorem Pole.principal (hf : Pole S p n m d f a) : Principal S p d m f := by
  obtain ⟨b, ib, _, qb⟩ := hf.fricke
  refine ⟨_, ib, _, qb, 0, tendsto_const_nhds.congr' (Eventually.of_forall fun z ↦ ?_)⟩
  have hq : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
  field_simp
  ring

private theorem lower {b : ℂ} (ia : a ∈ seriesOver S) (qa : HasQSeries a g)
    (ha : constantCoeff a = 0)
    (hb : Tendsto (fun z ↦ (p : ℂ) ^ d * f (frickeArg p z) - g z / seriesParam z ^ (m + 1))
      atImInfty (𝓝 b)) : Principal S p d m f := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr ha
  have iu : u ∈ seriesOver S := (shift_mem_seriesOver 1).mp (by simpa using ia)
  have qu : HasQSeries u (g / seriesParam) := by
    apply HasQSeries.unshift 1
    rw [pow_one, pow_one]
    convert qa using 1
    funext z
    exact mul_div_cancel₀ _ (Function.Periodic.qParam_ne_zero _)
  refine ⟨_, iu, _, qu, b, hb.congr' (Eventually.of_forall fun z ↦ ?_)⟩
  simp only [Pi.div_apply, div_div, pow_succ']

private theorem subtract_pole [Fact p.Prime] (h : Principal S p d (m + 1) f)
    {i j : ℕ} (hu : Pole S p i (m + 1) j g a) :
    ∃ c : ℂ, (∃ r ∈ S, (p : ℂ) ^ d * c = (p : ℂ) ^ j * r) ∧
      Principal S p d m (f - c • g) := by
  obtain ⟨u, iu, v, qv, b, hb⟩ := h
  obtain ⟨w, iw, cw, qw⟩ := hu.fricke
  let r := constantCoeff u
  have hr : r ∈ S := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using mem_seriesOver.mp iu 0
  have ic : C r ∈ seriesOver S := by
    refine mem_seriesOver.mpr fun n ↦ ?_
    rw [coeff_C]
    split
    · exact hr
    · exact zero_mem _
  let c := (p : ℂ) ^ j * r / p ^ d
  have he : (p : ℂ) ^ d * c = (p : ℂ) ^ j * r :=
    mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))
  refine ⟨c, ⟨r, hr, he⟩, lower (sub_mem iu (mul_mem ic iw)) (qv.sub (qw.smul r))
    (by simp [r, cw]) (hb.congr' (Eventually.of_forall fun z ↦ ?_))⟩
  have hq : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc, he]
  field_simp
  ring

private theorem no_pole [Fact p.Prime] (hl : Level p f) (hi : Tendsto f atImInfty (𝓝 0))
    (h : Principal S p d 0 f) : f = 0 := by
  obtain ⟨u, _, v, hv, b, hb⟩ := h
  apply zero_of_two_cusps hl.invariant hl.holo hi (b := (b + constantCoeff u) / p ^ d)
  refine ((hb.add hv.limit).div_const ((p : ℂ) ^ d)).congr'
    (Eventually.of_forall fun z ↦ ?_)
  simp only [pow_zero, div_one, sub_add_cancel]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (NeZero.ne _))

private theorem gap (hl : Level 11 f) (hi : Tendsto f atImInfty (𝓝 0))
    (h : Principal S 11 d 1 f) : f = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨u, iu, v, hv, b, hb⟩ := h
  have hq : Tendsto seriesParam atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have he : constantCoeff u / (11 : ℂ) ^ d = 0 := by
    apply simple_limit hl.invariant hl.holo hi
    have hg := (((hq.mul hb).add hv.limit).div_const ((11 : ℂ) ^ d))
    rw [zero_mul, zero_add] at hg
    refine hg.congr' (Eventually.of_forall fun z ↦ ?_)
    have hz : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
    push_cast
    field_simp
    ring
  exact no_pole hl hi (lower iu hv (by simpa using he) hb)

/-- For a family at prime level, a level function vanishing at infinity
with a principal part bounded by `p^(-d)` over `S` and pole order at most
`m` is a linear combination through index `m`. Multiplying the coefficient
of each index by `p^d` gives a multiple over `S` of its denominator power. -/
public theorem Family.descend [Fact p.Prime] (h : Family S p F A)
    (hl : Level p f) (hi : Tendsto f atImInfty (𝓝 0)) (hb : Principal S p d m f) :
    ∃ c : ℕ → ℂ, f = ∑ n ∈ Icc (start p) m, c n • F n ∧
      ∀ n ∈ Icc (start p) m, ∃ r ∈ S, (p : ℂ) ^ d * c n = (p : ℂ) ^ cost p n * r := by
  induction m generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    have hs : 0 < start p := by unfold start; split <;> decide
    rw [Icc_eq_empty_of_lt hs]
    simp [no_pole hl hi hb]
  | succ m ih =>
    by_cases hm : start p ≤ m + 1
    · have hf := h.basis _ hm
      obtain ⟨x, hx, hr⟩ := subtract_pole hb hf
      obtain ⟨c, hc, hi'⟩ := ih (hl.sub (hf.level.smul x))
        (by simpa using! hi.sub ((hf.limit (degree_pos hm)).const_mul x)) hr
      let u (i : ℕ) := if i = m + 1 then x else c i
      have hu (i : ℕ) (h : i ∈ Icc (start p) m) : u i = c i := by
        simp [u, Nat.ne_of_lt (Nat.lt_succ_of_le (mem_Icc.mp h).2)]
      refine ⟨u, ?_, ?_⟩
      · rw [sum_Icc_succ_top hm, sum_congr rfl (fun i h ↦ congrArg (· • F i) (hu i h)), ← hc,
          show u (m + 1) = x by simp [u], sub_add_cancel]
      · intro n hn
        by_cases e : n = m + 1
        · simpa [u, e] using hx
        have hn' : n ∈ Icc (start p) m := by
          simp only [mem_Icc] at hn ⊢
          omega
        rw [hu _ hn']
        exact hi' n hn'
    · have hp : p = 11 := by unfold start at hm; split at hm <;> omega
      subst p
      have hm0 : m = 0 := by simp [start] at hm; omega
      subst m
      refine ⟨0, ?_⟩
      simp [gap hl hi hb, start]

end MathlibExt.PartitionCongruences
