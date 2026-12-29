/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ResidueCancellation
public import MathlibExt.NumberTheory.PrimeClosure.PhaseDenominators
import MathlibExt.NumberTheory.PrimeClosure.SlowDrift
import Mathlib.Tactic

/-!
# Fourier discrepancy near a rational phase

Fix a reduced progression modulo the primorial through `w ≥ 1` and a rational `r`. For `B ≥ 0`
and `ε > 0`, partial summation extends the mean estimate at `r` to a bound of `(1/w + ε) N`
for the discrepancy throughout `|θ-r| N ≤ B` for all sufficiently large `N`.
-/

open Finset Filter
open scoped FourierTransform Topology

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Fourier sum of the difference between the normalized prime weights
in the progression `W n + b` and the constant one, on `0 ≤ n < N`. -/
@[expose] public noncomputable def discrepancy (W b N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ range N, ((primeWeight W b n : ℂ) - 1) * (𝐞 (θ * n) : ℂ)

private theorem rational_value (r : ℚ) [NeZero r.den] (n : ℕ) :
    (𝐞 ((r : ℝ) * n) : ℂ) = ZMod.stdAddChar ((r.num : ZMod r.den) * (n : ZMod r.den)) := by
  simpa using split_phase r r n

private theorem rational_mean (r : ℚ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, (𝐞 ((r : ℝ) * n) : ℂ)) / N)
      atTop (𝓝 (if r.den = 1 then 1 else 0)) := by
  let : NeZero r.den := ⟨r.den_ne_zero⟩
  split_ifs with h
  · have he (n : ℕ) : (𝐞 ((r : ℝ) * n) : ℂ) = 1 := by
      rw [rational_value, show (n : ZMod r.den) = 0 from
        (ZMod.natCast_eq_zero_iff ..).mpr (by rw [h]; exact one_dvd _)]
      simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    simp [he, hn.ne']
  · have hh := phase_separation (θ := r) (r := r) (by simp) (d := 1)
      (by decide) (by have := r.pos; omega)
    rw [Nat.cast_one, mul_one] at hh
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hp : 0 < 2 * ‖((r : ℝ) : UnitAddCircle)‖ := by
      have := (by positivity : 0 < 1 / (2 * (r.den : ℝ))).trans_le hh
      positivity
    apply squeeze_zero_norm (a := fun N : ℕ =>
      (1 / (2 * ‖((r : ℝ) : UnitAddCircle)‖)) / (N : ℝ))
    · intro N
      rw [norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ((le_div_iff₀ hp).mpr ?_) (by positivity)
      simpa [Nat.Ico_zero_eq_range, mul_comm] using
        geometric_bound (r : ℝ) (Nat.zero_le N)
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem progression_mean {W b : ℕ} (hb : Reduced W b) (r : ℚ) [NeZero r.den] :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      (primeWeight W b n : ℂ) * (𝐞 ((r : ℝ) * n) : ℂ)) / N) atTop
      (𝓝 (∑ s : ZMod r.den, (residueMass W b s : ℂ) *
        ZMod.stdAddChar ((r.num : ZMod r.den) * s))) := by
  let ψ (s : ZMod r.den) := ZMod.stdAddChar ((r.num : ZMod r.den) * s)
  have hf (s : ZMod r.den) (_ : s ∈ univ) :=
    ((Complex.continuous_ofReal.tendsto _).comp (hb.mass_class s)).mul_const (ψ s)
  refine (tendsto_finsetSum univ hf).congr fun N => ?_
  rw [← sum_fiberwise (range N) (fun n : ℕ => (n : ZMod r.den)), sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [rational_value, (mem_filter.mp hn).2]

/-- On a reduced progression modulo the primorial through `w ≥ 1`, for
fixed rational `r`, `B ≥ 0` and `ε > 0`, the Fourier discrepancy through
`n < N` is eventually at most `(1/w + ε) N` in norm throughout the
frequency window `|θ-r| N ≤ B`. -/
public theorem major_bound {w b : ℕ} (hw : 1 ≤ w) (hb : Reduced (primorial w) b)
    (r : ℚ) {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, |θ - r| * N ≤ B →
      ‖discrepancy (primorial w) b N θ‖ ≤ (1 / (w : ℝ) + ε) * N := by
  let : NeZero r.den := ⟨r.den_ne_zero⟩
  let f (n : ℕ) := ((primeWeight (primorial w) b n : ℂ) - 1) * (𝐞 ((r : ℝ) * n) : ℂ)
  have hu : IsUnit (r.num : ZMod r.den) :=
    (ZMod.isUnit_intCast_iff_isCoprime ..).mpr (Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using r.reduced.symm))
  have ht := (progression_mean hb r).sub (rational_mean r)
  have hf := slow_modulation f (ht.congr (fun N => by
    simp only [f, sub_mul, one_mul, sum_sub_distrib, sub_div])) hB he
  filter_upwards [hf] with N hn θ hθ
  have hh : discrepancy (primorial w) b N θ =
      ∑ n ∈ range N, f n * (𝐞 ((θ - r) * n) : ℂ) := by
    refine sum_congr rfl fun n _ => ?_
    unfold f
    rw [mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← add_mul, add_sub_cancel]
  rw [hh]
  exact (hn _ hθ).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (residue_cancellation hw b _ hu) _) (by positivity))

end MathlibExt.NumberTheory.PrimeClosure
