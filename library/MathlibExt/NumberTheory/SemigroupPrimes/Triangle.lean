/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Arcs
public import MathlibExt.NumberTheory.RamirezAlfonsinSkalba
import Mathlib.Tactic.FieldSimp

/-!
# The representation threshold as a triangle

For coprime natural generators `1 < c < d`, the bounded-coefficient identity
fixes the second coefficient modulo `c`. A natural number `n` has more than `ℓ`
representations as `cx + dy` with natural `x,y` precisely when it is at least
`ℓcd + d * residue n`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Finset Filter Topology

variable (g : Generators) (ℓ : ℕ)

/-- The natural cutoff `(ℓ + 1)cd - c - d` for coprime generators `1 < c < d`. -/
def cutoff := (ℓ + 1) * g.c * g.d - g.c - g.d

/-- For coprime generators `1 < c < d`, the primes up to `cutoff ℓ` with more than `ℓ`
representations as `cx + dy` for natural `x,y`. -/
def selected := (range (g.cutoff ℓ + 1)).filter fun n =>
  n.Prime ∧ ℓ < {p : ℕ × ℕ | g.c * p.1 + g.d * p.2 = n}.ncard

/-- For coprime natural generators `1 < c < d` and natural `ℓ`, the real cast of the cutoff equals
`(ℓ + 1)cd - c - d` computed in the reals. -/
theorem cutoff_cast :
    (g.cutoff ℓ : ℝ) = (ℓ + 1 : ℝ) * g.area - g.c - g.d := by
  have h1 := g.small
  have h2 := g.lt
  have hu : g.c + g.d ≤ (ℓ + 1) * g.c * g.d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    nlinarith [Nat.mul_le_mul_right g.d (show 2 ≤ g.c from h1)]
  rw [cutoff, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  unfold area
  ring

private theorem cutoff_ratio :
    (g.cutoff ℓ : ℝ) / g.area = ℓ + 1 - 1 / (g.d : ℝ) - 1 / (g.c : ℝ) := by
  have := g.c_pos
  have := g.d_pos
  rw [cutoff_cast, area]
  field_simp

/-- For fixed natural `ℓ`, the cutoff divided by `cd` tends to `ℓ + 1` as `c` tends to infinity
over coprime generators `1 < c < d`. -/
theorem tendsto_cutoff_ratio :
    Tendsto (fun g : Generators => (g.cutoff ℓ : ℝ) / g.area) large (𝓝 (ℓ + 1 : ℝ)) := by
  have h1 := (tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := c))).const_div_atTop (1 : ℝ)
  have h2 := (tendsto_natCast_atTop_atTop.comp tendsto_d).const_div_atTop (1 : ℝ)
  simp_rw [cutoff_ratio]
  simpa only [sub_zero, Function.comp_def] using
    ((tendsto_const_nhds (x := (ℓ + 1 : ℝ))).sub h2).sub h1

/-- For fixed natural `ℓ`, the cutoff tends to infinity as `c` tends to infinity over coprime
generators `1 < c < d`. -/
theorem tendsto_cutoff :
    Tendsto (fun g : Generators => (g.cutoff ℓ : ℝ)) large atTop := by
  have h := (tendsto_cutoff_ratio ℓ).pos_mul_atTop (by positivity) tendsto_area
  exact h.congr fun g => div_mul_cancel₀ _ g.area_pos.ne'

/-- For `1 < c < d` coprime, `exists_eq_of_ncard_twoGeneratorReps` identifies
the threshold for more than `ℓ` representations via the least residue of `n / d`
modulo `c`. -/
private theorem natural_threshold (n : ℕ) :
    ℓ < {p : ℕ × ℕ | g.c * p.1 + g.d * p.2 = n}.ncard ↔
      ℓ * g.c * g.d + g.d * g.residue n ≤ n := by
  let k := {p : ℕ × ℕ | g.c * p.1 + g.d * p.2 = n}.ncard
  obtain ⟨a, ha, b, hb, he⟩ := exists_eq_of_ncard_twoGeneratorReps g.c_pos g.d_pos
    g.cop n k rfl
  have h : g.d * b ≡ n [MOD g.c] := by
    have e := congrArg (Int.castRingHom (ZMod g.c)) he
    simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_add, Int.cast_mul,
      ZMod.natCast_self, zero_mul, mul_zero, zero_add] at e
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    exact e.symm
  have hy := (Nat.ModEq.cancel_left_of_coprime g.cop ((g.residue_congr n).trans h.symm))
    |>.eq_of_lt_of_lt (g.residue_lt n) hb
  rw [hy]
  change ℓ < k ↔ _
  have hu : (g.c : ℤ) * a < (g.c : ℤ) * g.d := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left ha g.c_pos
  have hp : (0 : ℤ) < g.c * (g.d : ℤ) := by exact_mod_cast Nat.mul_pos g.c_pos g.d_pos
  constructor
  · intro h'
    have hl : (ℓ : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hbig := mul_le_mul_of_nonneg_right hl hp.le
    have hn : (ℓ : ℤ) * g.c * g.d + (g.d : ℤ) * b ≤ n := by
      linarith only [he, hbig, show 0 ≤ (g.c : ℤ) * a by positivity]
    exact_mod_cast hn
  · intro h'
    by_contra! hle
    have hl : (k : ℤ) ≤ ℓ := by exact_mod_cast hle
    have hn : (ℓ : ℤ) * g.c * g.d + (g.d : ℤ) * b ≤ n := by exact_mod_cast h'
    linarith only [he, hu, hn, mul_le_mul_of_nonneg_right hl hp.le]

/-- For coprime generators `1 < c < d` and natural `ℓ`, a natural number `n` belongs to
`selected ℓ` exactly when it is prime, is at most the cutoff, and satisfies
`(ℓ + position n) * cd ≤ n`. -/
theorem mem_selected {n : ℕ} :
    n ∈ g.selected ℓ ↔ n.Prime ∧ n ≤ g.cutoff ℓ ∧
      (ℓ + g.position n) * g.area ≤ (n : ℝ) := by
  have := g.c_pos
  have h : (ℓ + g.position n) * g.area =
      ↑(ℓ * g.c * g.d + g.d * g.residue n) := by
    rw [position, area]
    push_cast
    field_simp
  rw [selected, mem_filter, mem_range, Nat.lt_succ_iff, natural_threshold, h, Nat.cast_le]
  tauto

/-- For coprime generators `1 < c < d`, each prime selected at threshold `ℓ` is strictly greater
than `ℓcd`. -/
theorem selected_lower {n : ℕ} (h : n ∈ g.selected ℓ) : ℓ * g.area < (n : ℝ) := by
  obtain ⟨hp, _, hle⟩ := (g.mem_selected ℓ).mp h
  have he : ℓ * g.area ≤ (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (g.position_mem n).1)
      g.area_pos.le) hle
  refine lt_of_le_of_ne he fun he' => ?_
  have hn : ℓ * g.c * g.d = n := by
    rw [area, ← mul_assoc] at he'
    exact_mod_cast he'
  rw [← hn] at hp
  exact Nat.not_prime_mul (by simp [g.small.ne']) (g.small.trans g.lt).ne' hp

end MetaMathlibExt.SemigroupPrimes.Generators
