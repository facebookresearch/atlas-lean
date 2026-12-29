/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PairEnergy
public import MathlibExt.NumberTheory.BoundedTernary.OddSplit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.BoundedTernary.DivisorGrowth
import MathlibExt.NumberTheory.BoundedTernary.CylinderCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# An odd split from many distinct moduli

There is an exponent `0 < u < 1/1000` for which the following holds for all sufficiently
large natural numbers `n` with irrational square root. Set `R = n^u`. Suppose there is a
finite family of at least `√n/R` root data with distinct moduli in `[√n/R, √n R]`.
Without an odd split of `n`, the cover would have fewer centers than the count of
nearby pairs requires.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Real Filter

/-- There exists a finite family of root data with distinct moduli in the band at
`√n` and `R` whose cardinality times `R` is at least `√n`. -/
@[expose] public def ManyRoots (n : ℕ) (R : ℝ) : Prop :=
  ∃ s : Finset (RootDatum n), Set.InjOn (fun p : RootDatum n => p.a) s ∧
    (∀ p ∈ s, p.InBand √n R) ∧ √n ≤ R * s.card

private lemma incompatible {s t R σ : ℝ} (ht : 1 ≤ t)
    (hr : 100000000000000000000 ≤ R) (hl : R ^ 60 * t ^ σ < t)
    (h₁ : t ≤ R * s)
    (h₂ : s ^ 2 ≤ 30000000000 * R ^ 2 * t ^ σ * (2 * t * R ^ 52)) : False := by
  have ht' : 0 < t := by linarith
  have hr' : 1 ≤ R := by linarith
  have h₃ : 60000000000 * R ^ 56 ≤ R ^ 60 := by
    have h₄ : 60000000000 ≤ R ^ 4 :=
      (by linarith : 60000000000 ≤ R).trans (le_self_pow₀ hr' (by decide))
    rw [show 60 = 4 + 56 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  have h : t ^ 2 < t ^ 2 :=
    calc
      _ ≤ (R * s) ^ 2 := pow_le_pow_left₀ ht'.le h₁ 2
      _ ≤ R ^ 2 * (30000000000 * R ^ 2 * t ^ σ * (2 * t * R ^ 52)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = 60000000000 * R ^ 56 * t ^ σ * t := by ring
      _ ≤ R ^ 60 * t ^ σ * t := by gcongr
      _ < t ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hl ht'
  exact lt_irrefl _ h

private lemma compare_powers {σ : ℝ} (hu : σ < 1) {x : ℝ} (hx : 1 < x) :
    (x ^ ((1 - σ) / 2000)) ^ 60 * (√x) ^ σ < √x := by
  have hp : 0 < x := by linarith
  rw [sqrt_eq_rpow, ← rpow_mul_natCast hp.le, ← rpow_mul hp.le, ← rpow_add hp]
  apply rpow_lt_rpow_of_exponent_lt hx
  push_cast
  linarith

/-- There is an exponent `0 < u < 1/1000` such that, for all sufficiently large
natural numbers `n` with irrational square root, `ManyRoots n (n^u)` implies that
`n` is a square plus a product of two odd factors with squares at most `n`. -/
public theorem exists_band_exponent :
    ∃ u : ℝ, 0 < u ∧ u < 1 / 1000 ∧ ∀ᶠ n : ℕ in atTop,
      Irrational √n → ManyRoots n ((n : ℝ) ^ u) → OddSplit n := by
  obtain ⟨σ, hs, hu, hc⟩ := Cylinder.exists_cover_exponent
  let u := (1 - σ) / 2000
  have hp : 0 < u := by unfold u; linarith
  refine ⟨u, hp, by unfold u; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 40, eventually_divisor_bound hp,
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 100000000000000000000)] with n hn hdiv hr
  intro hi hm
  obtain ⟨s, ha, hb, hs'⟩ := hm
  let R := (n : ℝ) ^ u
  change 100000000000000000000 ≤ R at hr
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have ht : 1 ≤ √n := one_le_sqrt.mpr hn'.le
  have ht' : 0 < √n := by linarith
  have he := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hl : R ^ 60 * (√n) ^ σ < √n := compare_powers hu hn'
  have hl' : R ^ 60 < √n :=
    (le_mul_of_one_le_right (by positivity) (one_le_rpow ht (by linarith : 0 ≤ σ))).trans_lt hl
  have hT (d : ℕ) (hd : d ≤ 40 * n ^ 2) : (d.divisors.card : ℝ) ≤ R := by
    apply hdiv d
    rw [pow_succ' n 2]
    exact hd.trans (Nat.mul_le_mul_right _ hn)
  by_contra h
  obtain ⟨S, hS, hx⟩ := hc he ht' hi h (by linarith : 1 ≤ R) ht
  have hE := RootDatum.card_sq_le_cover s S he ht' hi (by omega) hr hl' hT ha hb
    (fun p h => hx p (hb p h))
  exact incompatible ht hr hl hs'
    (hE.trans (mul_le_mul_of_nonneg_right hS (by positivity)))

end MathlibExt.NumberTheory.BoundedTernary
