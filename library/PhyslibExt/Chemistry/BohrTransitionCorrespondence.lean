/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.Basic
public import PhyslibExt.Chemistry.BohrCircularOrbits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correspondence limit of Bohr transition frequencies

For the hydrogen levels `E n = -R / n²`, the frequency `(E n - E (n - k)) / h` emitted in a
jump of `k` levels approaches `k` times the classical orbital frequency `2 R / (h n³)` as `n` grows,
with a first-order correction `3 k / (2 n)`. For a modified quantization rule with constant `c`,
the ratio tends to `2 c`, which is `1` exactly for Bohr's choice `c = 1 / 2`.
-/

open Asymptotics Filter Topology

namespace WantedExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- The real value of a positive natural number is at least one. -/
private theorem one_le_pnat_cast (n : ℕ+) : (1 : ℝ) ≤ ((n : ℕ) : ℝ) :=
  Nat.one_le_cast.mpr n.pos

/-- Hydrogen-like energy of the level `n`, with `Z = 1`. -/
private theorem hydrogenEnergy_one (S : ℝ) (n : ℕ+) :
    hydrogenEnergy 1 S n = -S / ((n : ℕ) : ℝ) ^ 2 := by
  change -((1 : ℝ) ^ 2 * S) / ((n : ℕ) : ℝ) ^ 2 = _
  ring

/-- Hydrogen-like energy of the level `n - k`, with `Z = 1`. -/
private theorem hydrogenEnergy_one_sub (S : ℝ) (n : ℕ+) {k : ℕ} (hk : k < (n : ℕ))
    (p : 0 < (n : ℕ) - k) :
    hydrogenEnergy 1 S ⟨(n : ℕ) - k, p⟩ = -S / (((n : ℕ) : ℝ) - k) ^ 2 := by
  change -((1 : ℝ) ^ 2 * S) / (((n : ℕ) - k : ℕ) : ℝ) ^ 2 = _
  rw [Nat.cast_sub hk.le]
  ring

/-- Positive natural numbers tend to infinity. -/
private theorem tendsto_pnat_val_atTop : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => h) fun b => ⟨⟨b + 1, Nat.succ_pos b⟩, Nat.le_succ b⟩

/-- Positive natural numbers tend to infinity as reals. -/
private theorem tendsto_pnat_cast_atTop :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_pnat_val_atTop

/-- Eventually along `ℕ+`, a natural number is below `n`. -/
private theorem eventually_lt_pnat (k : ℕ) : ∀ᶠ n : ℕ+ in atTop, k < (n : ℕ) :=
  tendsto_pnat_val_atTop.eventually (eventually_gt_atTop k)

/-- The rational function `x (2 x - k) / (2 (x - k)²)` tends to `1` along the positive
naturals. -/
private theorem tendsto_ratio (k : ℝ) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) * (2 * ((n : ℕ) : ℝ) - k) /
      (2 * (((n : ℕ) : ℝ) - k) ^ 2)) atTop (𝓝 1) := by
  have hy : Tendsto (fun n : ℕ+ => (((n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_pnat_cast_atTop
  have hlim : Tendsto (fun n : ℕ+ => (2 - k * (((n : ℕ) : ℝ))⁻¹) /
      (2 * (1 - k * (((n : ℕ) : ℝ))⁻¹) ^ 2)) atTop (𝓝 ((2 - k * 0) / (2 * (1 - k * 0) ^ 2))) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hy)).div
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hy)).pow 2))
      (by norm_num))
  have h1 : (2 - k * 0) / (2 * (1 - k * 0) ^ 2) = (1 : ℝ) := by norm_num
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_pnat_cast_atTop.eventually (eventually_gt_atTop (|k| + 1))] with n hn
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by linarith [abs_nonneg k]
  have hNk : ((n : ℕ) : ℝ) - k ≠ 0 := by linarith [le_abs_self k]
  field_simp

/-- The bounds `f n < ν n 1 < f (n - 1)`, in closed form at `x = n ≥ 2`. -/
private theorem one_level_bounds {R h x : ℝ} (hR : 0 < R) (hh : 0 < h) (hx : 2 ≤ x) :
    2 * R / (h * x ^ 3) < R / h * (1 * (2 * x - 1)) / (x ^ 2 * (x - 1) ^ 2) ∧
      R / h * (1 * (2 * x - 1)) / (x ^ 2 * (x - 1) ^ 2) < 2 * R / (h * (x - 1) ^ 3) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  constructor
  · rw [← sub_pos]
    have e : R / h * (1 * (2 * x - 1)) / (x ^ 2 * (x - 1) ^ 2) - 2 * R / (h * x ^ 3) =
        R * (3 * x - 2) / (h * x ^ 3 * (x - 1) ^ 2) := by
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hR (by linarith)) (mul_pos (mul_pos hh (pow_pos hx0 3)) (pow_pos hx1 2))
  · rw [← sub_pos]
    have e : 2 * R / (h * (x - 1) ^ 3) - R / h * (1 * (2 * x - 1)) / (x ^ 2 * (x - 1) ^ 2) =
        R * (3 * x - 1) / (h * x ^ 2 * (x - 1) ^ 3) := by
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hR (by linarith)) (mul_pos (mul_pos hh (pow_pos hx0 2)) (pow_pos hx1 3))

/-- Correspondence limit of Bohr transition frequencies. For positive real Rydberg energy
`R` and Planck constant `h`, put `E n = hydrogenEnergy 1 R n = -R / n²` and
`f n = 2 * R / (h * n³)`, with positive principal indices `n : ℕ+`. For natural
`k` with `1 ≤ k < n`, the emitted frequency is `ν n k = (E n - E (n-k)) / h`.
The total function `ν` is extended by zero when `k ≥ n`.

1. `ν n k = (R / h) * k * (2*n-k) / (n² * (n-k)²)`.
2. `ν n k / (k * f n) = n * (2*n-k) / (2 * (n-k)²) > 1`. For each fixed
   positive natural `k`, this ratio tends to `1` along `atTop` on `ℕ+`, and its
   difference from `1 + 3*k/(2*n)` is `O(n⁻²)`.
3. For `n ≥ 2`, `f n < ν n 1 < f (n-1)`.
4. For `c > 0`, consider any family of positive-radius, positive-speed circular
   Coulomb orbits of mass `m > 0` and coupling `q > 0`, satisfying
   `m * v n² / r n = q / r n²` and the modified rule
   `-(m * v n² / 2 - q / r n) = c * n * h * (v n / (2 * π * r n))`.
   With `R = m * q² / (2 * (h / (2 * π))²)` and `R_c = R / (4*c²)`, their
   energies are `hydrogenEnergy 1 R_c n = -R_c / n²`, and their orbital frequencies
   are `f_c n = R_c / (c * h * n³)`. For their energy-difference frequencies,
   `ν_c n 1 / f_c n → 2*c`; this ratio tends to `1` exactly when `c = 1/2`.

The circular-orbit conventions are those of `PhyslibExt.Physics.bohr_circular_orbits`.
Emission is modeled as the energy difference divided by `h`.

Source: N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), 1–25, Part I, Section 3, pp. 12–14,
https://doi.org/10.1080/14786441308634955.
The strict finite-index bounds and the explicit first-order remainder are algebraic refinements of
the model; they are not attributed here to that passage.

Source: `QuantumMechanics.HydrogenAtom.transitionFrequency_eq`,
https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L274,
for the Rydberg transition-frequency identity, not the asymptotic or modified-orbit claims. -/
public theorem bohr_transition_correspondence {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    let N : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ)
    let E : ℕ+ → ℝ := hydrogenEnergy 1 R
    let f : ℕ+ → ℝ := fun n => 2 * R / (h * N n ^ 3)
    let ν : ℕ+ → ℕ → ℝ := fun n k =>
      if hk : k < (n : ℕ) then
        (E n - E ⟨(n : ℕ) - k, Nat.sub_pos_of_lt hk⟩) / h
      else 0
    (∀ (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)),
      ν n k = R / h * ((k : ℝ) * (2 * N n - k)) /
        (N n ^ 2 * (N n - k) ^ 2)) ∧
    ((∀ (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)),
      ν n k / ((k : ℝ) * f n) = N n * (2 * N n - k) / (2 * (N n - k) ^ 2) ∧
      1 < ν n k / ((k : ℝ) * f n)) ∧
      ∀ (k : ℕ) (hk : 1 ≤ k),
        Tendsto (fun n : ℕ+ => ν n k / ((k : ℝ) * f n)) atTop (𝓝 1) ∧
        ((fun n : ℕ+ => ν n k / ((k : ℝ) * f n) - 1 - 3 * k / (2 * N n))
          =O[atTop] fun n : ℕ+ => 1 / N n ^ 2)) ∧
    (∀ (n : ℕ+) (hn : 2 ≤ (n : ℕ)),
      f n < ν n 1 ∧
        ν n 1 < f ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn)⟩) ∧
    (∀ (c m q : ℝ) (hc : 0 < c) (hm : 0 < m) (hq : 0 < q)
      (hmodel : R = m * q ^ 2 / (2 * (h / (2 * Real.pi)) ^ 2))
      (r v : ℕ+ → ℝ)
      (horbits : ∀ n : ℕ+,
        0 < r n ∧ 0 < v n ∧ m * v n ^ 2 / r n = q / r n ^ 2)
      (hrule : ∀ n : ℕ+, -(m * v n ^ 2 / 2 - q / r n) =
        c * N n * h * (v n / (2 * Real.pi * r n))),
        let R_c : ℝ := R / (4 * c ^ 2)
        let E_c : ℕ+ → ℝ := fun n => m * v n ^ 2 / 2 - q / r n
        let f_c : ℕ+ → ℝ := fun n => v n / (2 * Real.pi * r n)
        let ν_c : ℕ+ → ℕ → ℝ := fun n k =>
          if hk : k < (n : ℕ) then
            (E_c n - E_c ⟨(n : ℕ) - k, Nat.sub_pos_of_lt hk⟩) / h
          else 0
        (∀ n : ℕ+, E_c n = hydrogenEnergy 1 R_c n ∧
          f_c n = R_c / (c * h * N n ^ 3)) ∧
        Tendsto (fun n : ℕ+ => ν_c n 1 / f_c n) atTop (𝓝 (2 * c)) ∧
        (Tendsto (fun n : ℕ+ => ν_c n 1 / f_c n) atTop (𝓝 1) ↔ c = 1 / 2)) := by
  intro N E f ν
  -- The emitted frequency in closed form.
  have hν (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)) :
      ν n k = R / h * ((k : ℝ) * (2 * ((n : ℕ) : ℝ) - k)) /
        (((n : ℕ) : ℝ) ^ 2 * (((n : ℕ) : ℝ) - k) ^ 2) := by
    have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := one_le_pnat_cast n
    have hk' : (k : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_lt.mpr hkn
    have hNk : ((n : ℕ) : ℝ) - k ≠ 0 := by linarith
    have hN0 : ((n : ℕ) : ℝ) ≠ 0 := by linarith
    have hdef : ν n k = (E n - E ⟨(n : ℕ) - k, Nat.sub_pos_of_lt hkn⟩) / h := by
      simp only [ν, hkn, ↓reduceDIte]
    rw [hdef]
    simp only [E]
    rw [hydrogenEnergy_one_sub R n hkn, hydrogenEnergy_one]
    field_simp
    ring
  -- The ratio to `k` classical frequencies.
  have hratio (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)) :
      ν n k / ((k : ℝ) * f n) = ((n : ℕ) : ℝ) * (2 * ((n : ℕ) : ℝ) - k) /
        (2 * (((n : ℕ) : ℝ) - k) ^ 2) := by
    have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := one_le_pnat_cast n
    have hk0 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk' : (k : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_lt.mpr hkn
    have hNk : ((n : ℕ) : ℝ) - k ≠ 0 := by linarith
    have hN0 : ((n : ℕ) : ℝ) ≠ 0 := by linarith
    have hk0' : (k : ℝ) ≠ 0 := by linarith
    rw [hν n k hk hkn]
    simp only [f, N]
    field_simp
  refine ⟨hν, ⟨fun n k hk hkn => ⟨hratio n k hk hkn, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · -- The ratio exceeds one.
    rw [hratio n k hk hkn]
    have hk0 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk' : (k : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_lt.mpr hkn
    have hpos : 0 < 2 * (((n : ℕ) : ℝ) - k) ^ 2 := by
      have : 0 < ((n : ℕ) : ℝ) - k := by linarith
      positivity
    rw [one_lt_div hpos]
    nlinarith
  · -- The ratio tends to one.
    refine (tendsto_ratio k).congr' ?_
    filter_upwards [eventually_lt_pnat k] with n hn
    exact (hratio n k hk hn).symm
  · -- The first-order remainder is `O(n⁻²)`.
    have hk0 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    refine IsBigO.of_bound (8 * (k : ℝ) ^ 2) ?_
    filter_upwards [eventually_lt_pnat (2 * k)] with n hn
    have hn' : 2 * (k : ℝ) < ((n : ℕ) : ℝ) := by
      have := (Nat.cast_lt (α := ℝ)).mpr hn
      push_cast at this
      exact this
    have hkn : k < (n : ℕ) := by omega
    have hNk : 0 < ((n : ℕ) : ℝ) - k := by linarith
    have hN : 0 < ((n : ℕ) : ℝ) := by linarith
    have hexpr : ν n k / ((k : ℝ) * f n) - 1 - 3 * k / (2 * N n) =
        (k : ℝ) ^ 2 * (4 * ((n : ℕ) : ℝ) - 3 * k) /
          (2 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - k) ^ 2) := by
      rw [hratio n k hk hkn]
      simp only [N]
      field_simp
      ring
    have h4 : 0 ≤ 4 * ((n : ℕ) : ℝ) - 3 * k := by linarith
    rw [hexpr, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / N n ^ 2), abs_of_nonneg (by positivity)]
    simp only [N]
    rw [div_le_iff₀ (by positivity)]
    have h2 : ((n : ℕ) : ℝ) ^ 2 ≤ 4 * (((n : ℕ) : ℝ) - k) ^ 2 := by nlinarith
    have hk2 : 0 ≤ (k : ℝ) ^ 2 := by positivity
    calc (k : ℝ) ^ 2 * (4 * ((n : ℕ) : ℝ) - 3 * k) ≤ (k : ℝ) ^ 2 * (4 * ((n : ℕ) : ℝ)) := by
          nlinarith
      _ = 8 * (k : ℝ) ^ 2 * (1 / ((n : ℕ) : ℝ) ^ 2) *
            (2 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) ^ 2 / 4)) := by
          field_simp
          ring
      _ ≤ 8 * (k : ℝ) ^ 2 * (1 / ((n : ℕ) : ℝ) ^ 2) *
            (2 * ((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - k) ^ 2) := by
          gcongr
          linarith
  · -- The finite-index bounds for a jump of one level.
    intro n hn
    have hN : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by
      have h2 := (Nat.cast_le (α := ℝ)).mpr hn
      rwa [Nat.cast_ofNat] at h2
    have h1n : 1 < (n : ℕ) := by omega
    have hfsub : f ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn)⟩ =
        2 * R / (h * (((n : ℕ) : ℝ) - 1) ^ 3) := by
      change 2 * R / (h * (((n : ℕ) - 1 : ℕ) : ℝ) ^ 3) = _
      rw [Nat.cast_sub h1n.le, Nat.cast_one]
    rw [hν n 1 le_rfl h1n, hfsub]
    simpa only [f, N, Nat.cast_one] using one_level_bounds hR hh hN
  · -- The modified quantization rule.
    intro c m q hc hm hq hmodel r v horbits hrule R_c E_c f_c ν_c
    have hπ : 0 < Real.pi := Real.pi_pos
    -- Balance of forces, without denominators.
    have hbal (n : ℕ+) : m * v n ^ 2 * r n = q := by
      obtain ⟨hr, -, hb⟩ := horbits n
      rw [div_eq_div_iff hr.ne' (pow_ne_zero 2 hr.ne')] at hb
      exact mul_right_cancel₀ hr.ne' (by linear_combination hb)
    -- The modified rule, without denominators.
    have hrule' (n : ℕ+) : Real.pi * q = c * ((n : ℕ) : ℝ) * h * v n := by
      have hr := (horbits n).1
      have h2 : -(m * v n ^ 2 / 2 - q / r n) -
          c * ((n : ℕ) : ℝ) * h * (v n / (2 * Real.pi * r n)) = 0 := sub_eq_zero.mpr (hrule n)
      have e : Real.pi * q - c * ((n : ℕ) : ℝ) * h * v n =
          2 * Real.pi * r n * (-(m * v n ^ 2 / 2 - q / r n) -
            c * ((n : ℕ) : ℝ) * h * (v n / (2 * Real.pi * r n))) -
          Real.pi * (q - m * v n ^ 2 * r n) := by
        field_simp
        ring
      rw [h2, hbal n] at e
      linarith
    -- Speed and radius of the modified orbits.
    have hv (n : ℕ+) : v n = Real.pi * q / (c * ((n : ℕ) : ℝ) * h) := by
      have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := one_le_pnat_cast n
      rw [eq_div_iff (by positivity)]
      linear_combination -1 * hrule' n
    have hr (n : ℕ+) : r n = c ^ 2 * ((n : ℕ) : ℝ) ^ 2 * h ^ 2 / (m * Real.pi ^ 2 * q) := by
      have key : q * (r n * (m * Real.pi ^ 2 * q)) = q * (c ^ 2 * ((n : ℕ) : ℝ) ^ 2 * h ^ 2) := by
        linear_combination (r n * m * (Real.pi * q + c * ((n : ℕ) : ℝ) * h * v n)) * hrule' n +
          (c * ((n : ℕ) : ℝ) * h) ^ 2 * hbal n
      rw [eq_div_iff (by positivity)]
      exact mul_left_cancel₀ hq.ne' key
    have hE (n : ℕ+) : E_c n = hydrogenEnergy 1 R_c n := by
      have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := one_le_pnat_cast n
      have hrn := (horbits n).1
      have hmv : m * v n ^ 2 = q / r n := by
        rw [eq_div_iff hrn.ne']
        exact hbal n
      change m * v n ^ 2 / 2 - q / r n = hydrogenEnergy 1 (R / (4 * c ^ 2)) n
      rw [hydrogenEnergy_one, hmv, hr n, hmodel]
      field_simp
      ring
    have hf (n : ℕ+) : f_c n = R_c / (c * h * ((n : ℕ) : ℝ) ^ 3) := by
      have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := one_le_pnat_cast n
      change v n / (2 * Real.pi * r n) = R / (4 * c ^ 2) / (c * h * ((n : ℕ) : ℝ) ^ 3)
      rw [hv n, hr n, hmodel]
      field_simp
      ring
    -- The ratio for a jump of one level.
    have hratio_c (n : ℕ+) (hn : 1 < (n : ℕ)) :
        ν_c n 1 / f_c n = c * (((n : ℕ) : ℝ) * (2 * ((n : ℕ) : ℝ) - 1) /
          (((n : ℕ) : ℝ) - 1) ^ 2) := by
      have hN : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by
        have h2 := (Nat.cast_lt (α := ℝ)).mpr hn
        rw [Nat.cast_one] at h2
        have h3 : ((n : ℕ) : ℝ) = (((n : ℕ) - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hn.le, Nat.cast_one]
          ring
        have h4 : (1 : ℝ) ≤ (((n : ℕ) - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        linarith
      have hN1 : ((n : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hN0 : ((n : ℕ) : ℝ) ≠ 0 := by linarith
      have hdef : ν_c n 1 = (E_c n - E_c ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩) / h := by
        simp only [ν_c, hn, ↓reduceDIte]
      rw [hdef, hE ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩, hE n, hf n,
        hydrogenEnergy_one_sub _ n hn, hydrogenEnergy_one]
      simp only [R_c, Nat.cast_one]
      field_simp
      ring
    have hlim : Tendsto (fun n : ℕ+ => ν_c n 1 / f_c n) atTop (𝓝 (2 * c)) := by
      have h := (tendsto_ratio 1).const_mul (2 * c)
      rw [mul_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_lt_pnat 1] with n hn
      have hN : (1 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn
      have hN1 : ((n : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      rw [hratio_c n hn]
      field_simp
    refine ⟨fun n => ⟨hE n, hf n⟩, hlim, ⟨fun h1 => ?_, fun hc2 => ?_⟩⟩
    · have := tendsto_nhds_unique hlim h1
      linarith
    · rw [hc2] at hlim
      simpa using hlim

end WantedExt.Physics
