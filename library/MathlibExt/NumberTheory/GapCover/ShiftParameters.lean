/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.PrimeMoments
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Shifts spaced by a primorial

For fixed positive `k`, once `w` is large the first `k` nonnegative multiples
of the primorial of `w` satisfy the shift hypotheses uniformly on all prime
intervals `(w,R]` with `R > 1`.
-/

open Finset Real Filter

namespace MathlibExt.NumberTheory.GapCover

/-- The `k` shifts starting at zero with step the primorial of `w`. -/
@[expose] public def offsets (w k : ℕ) (j : Fin k) : ℕ :=
  j.val * primorial w

/-- By `Nat.Prime.dvd_primorial_iff`, each prime greater than `w` is coprime to the
primorial of `w`. -/
public lemma prime_coprime_primorial {w p : ℕ} (hp : p.Prime) (hw : w < p) :
    p.Coprime (primorial w) := by
  rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
  exact hw.not_ge

/-- When `k ≤ w`, the offsets are distinct modulo every prime greater than `w`. -/
public lemma offsets_distinct {w k p : ℕ} (hp : p.Prime) (hw : w < p) (hk : k ≤ w) :
    Function.Injective (fun j => (offsets w k j : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro i j h
  simp only [offsets, Nat.cast_mul] at h
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (prime_coprime_primorial hp hw).symm
  have he := congrArg ZMod.val (mul_right_cancel₀ hu.ne_zero h)
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le (hk.trans hw.le)),
    ZMod.val_natCast_of_lt (j.isLt.trans_le (hk.trans hw.le))] at he
  exact Fin.ext he

private lemma small_error (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ R : ℕ,
      ∑ p : gapPrimes w R, 100 * ((k : ℝ) / p.val) ^ 2 ≤ 1 / 100 := by
  have hs : Summable (fun p : ℕ => 100 * ((k : ℝ) / p) ^ 2) := by
    refine ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left
      (100 * (k : ℝ) ^ 2) |>.congr ?_
    intro p
    ring
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (1 / 100) (by norm_num)
  filter_upwards [eventually_ge_atTop (s.sup id)] with w hw R
  have hd : Disjoint (gapPrimes w R) s := by
    apply Finset.disjoint_left.mpr
    intro p hp hps
    exact (mem_gapPrimes.mp hp).2.1.not_ge ((le_sup (f := id) hps).trans hw)
  rw [← sum_subtype (gapPrimes w R) (fun _ => Iff.rfl) (fun p => 100 * ((k : ℝ) / p) ^ 2)]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs' _ hd).le)

/-- For positive `k`, eventually in `w` the offsets satisfy `ShiftData` on the
primes in `(w,R]` simultaneously for every `R > 1`. -/
public theorem eventually_shiftData {k : ℕ} (hk : 0 < k) :
    ∀ᶠ w : ℕ in atTop, ∀ R : ℕ, 1 < R →
      ShiftData (fun p : gapPrimes w R => p.val) R (offsets w k) := by
  filter_upwards [small_error k, eventually_ge_atTop k,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (100 * (k : ℝ))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((20 * (k : ℝ) ^ 2) ^ 2))] with w he hw hb hd R hR
  have h (p : gapPrimes w R) := mem_gapPrimes.mp p.property
  have hl (p : gapPrimes w R) : (w : ℝ) ≤ p.val := by exact_mod_cast (h p).2.1.le
  refine ⟨hk, hR, Subtype.val_injective, fun p => (h p).2.2, fun p => hb.trans (hl p), ?_,
    he R, fun p => offsets_distinct (h p).1 (h p).2.1 hw⟩
  intro p
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (h p).1.pos
  have hs : 20 * (k : ℝ) ^ 2 ≤ √p.val :=
    (le_sqrt (by positivity) hp.le).mpr (hd.trans (hl p))
  rw [div_le_div_iff₀ hp (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)

end MathlibExt.NumberTheory.GapCover
