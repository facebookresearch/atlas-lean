/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.ReciprocalSets
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.ModEq
import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large reciprocal sums in a reduced progression

Use the relative Dirichlet density and the logarithmic estimate
for the sum over all primes. One exponent greater than one suffices
for any given finite lower bound.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Filter Topology MetaMathlibExt.NumberTheory.PrimeCounting

/-- For any positive modulus m and a coprime to m, the primes congruent
to a have unbounded finite reciprocal sums. This uses
`dirichlet_density_primes_arithmetic_progression` and `prime_sums_near_one`. -/
theorem rich_progression {a m : ℕ} (hm : 0 < m) (ha : a.Coprime m) :
    Rich {q : ℕ | q.Prime ∧ q ≡ a [MOD m]} := by
  intro M
  let c := 1 / (m.totient : ℝ) / 2
  have ht := Nat.totient_pos.mpr hm
  have hc : 0 < c := by unfold c; positivity
  have hr := (dirichlet_density_primes_arithmetic_progression a m hm ha).eventually
    (lt_mem_nhds (show c < 1 / (m.totient : ℝ) from half_lt_self (by positivity)))
  obtain ⟨C, -, hb⟩ := prime_sums_near_one.1.exists_nonneg
  have hsub : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      sub_pos.mpr hx⟩
    simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp hsub).eventually
    (eventually_lt_atBot (-(max 0 (M / c)) - C))
  obtain ⟨x, hx, hd, he, hl⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hr.and (hb.bound.and hlog))).exists
  change 1 < x at hx
  let B := ∑' q : {q : ℕ // q.Prime}, (q.val : ℝ) ^ (-x)
  let P := fun q : ℕ => q.Prime ∧ q ≡ a [MOD m]
  let f := fun q : Subtype P => (q.val : ℝ) ^ (-x)
  change c < (∑' q, f q) / B at hd
  change Real.log (x - 1) < _ at hl
  change ‖B - Real.log (1 / (x - 1))‖ ≤ C * ‖(1 : ℝ)‖ at he
  rw [Real.norm_eq_abs, one_div, Real.log_inv, abs_le, norm_one, mul_one] at he
  have hB : max 0 (M / c) < B := by linarith
  have hB' := (le_max_left _ _).trans_lt hB
  have hM := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hB)
  have hgt : M < ∑' q, f q := lt_trans (by rwa [mul_comm]) ((lt_div_iff₀ hB').mp hd)
  have hs : Summable f := (Real.summable_nat_rpow.mpr (show -x < -1 by linarith)).subtype P
  obtain ⟨s, h⟩ := (hs.hasSum.eventually (lt_mem_nhds hgt)).exists
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, _, rfl⟩ := mem_image.mp hq
    exact r.property
  rw [sum_image Subtype.val_injective.injOn]
  refine lt_of_lt_of_le h (sum_le_sum fun q _ => ?_)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q.property.1.one_le) (by linarith)

end MathlibExt.NumberTheory.SquarefullSums
