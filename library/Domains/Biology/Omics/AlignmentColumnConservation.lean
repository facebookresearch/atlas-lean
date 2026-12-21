/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Combinatorial-entropy conservation of an alignment column

A column of `N` aligned homologous proteins is represented by the counts of its 21 symbols
(20 amino acids and a gap). The family conservation score is the change in the natural log
of the number of distinct column arrangements after one occurrence of a present symbol is
replaced by a different symbol. Only the original column counts and the two symbols matter,
not which family member carries the replaced occurrence. The distinctness and presence
conditions, together with the count total, ensure `N ≥ 1`. The destination may have count zero.

## References

* Boris Reva, Yevgeniy Antipin and Chris Sander,
  *Predicting the functional impact of protein mutations: application to cancer genomics*,
  Nucleic Acids Research **39** (2011), e118, Materials and Methods, equations (1)–(3),
  [doi:10.1093/nar/gkr407](https://doi.org/10.1093/nar/gkr407).
-/

public section

open scoped BigOperators Nat

namespace Domains.Biology.Omics.AlignmentColumnConservation

-- Change just the two counts, subtracting one occurrence of the source symbol.
private def substitutedCounts (counts : Fin 21 → ℕ) (wt mt : Fin 21) : Fin 21 → ℕ :=
  Function.update (Function.update counts wt (counts wt - 1)) mt (counts mt + 1)

/-- **Combinatorial-entropy conservation score of a substitution.** An alignment column of `N`
homologous proteins has counts `counts` summing to `N`, indexed by 21 symbols (20 amino acids
and a gap). For distinct symbols `wt` and `mt` with positive source count, change one
occurrence of `wt` to `mt`. The score is the new entropy minus the old entropy, where the
entropy of counts `n` summing to `N` is `ln (N! / ∏ a, (n a)!)`, with natural logarithm and
`0! = 1`. The source count forces `N ≥ 1`; the destination need not be present. The score
is independent of which occurrence of `wt` is replaced.

See Reva, Antipin and Sander, *Predicting the functional impact of protein mutations:
application to cancer genomics*, Materials and Methods, equations (1)–(3). -/
noncomputable def conservationScore (counts : Fin 21 → ℕ) {N : ℕ}
    (_htotal : ∑ a, counts a = N) (wt mt : Fin 21) (_hne : wt ≠ mt)
    (_hwt : 0 < counts wt) : ℝ :=
  Real.log (Nat.multinomial Finset.univ (substitutedCounts counts wt mt) : ℝ) -
    Real.log (Nat.multinomial Finset.univ counts : ℝ)

/-- **Count-ratio formula for the conservation score.** For a column of `N` proteins whose
21 symbol counts sum to `N`, replacing one occurrence of a present symbol `wt` by a distinct
symbol `mt` gives `ln (counts wt / (counts mt + 1))`, using real division and natural log.
Both sides of the ratio are positive, including when `counts mt = 0`.
This is equation (3) of Reva, Antipin and Sander (2011), with the log ratio inverted and its
leading minus sign removed. -/
theorem conservationScore_eq_log_ratio (counts : Fin 21 → ℕ) {N : ℕ}
    (htotal : ∑ a, counts a = N) (wt mt : Fin 21) (hne : wt ≠ mt)
    (hwt : 0 < counts wt) :
    conservationScore counts htotal wt mt hne hwt =
      Real.log ((counts wt : ℝ) / (counts mt + 1 : ℝ)) := by
  let s : Finset (Fin 21) := (Finset.univ.erase wt).erase mt
  let c := substitutedCounts counts wt mt
  have hmem : mt ∈ (Finset.univ : Finset (Fin 21)).erase wt := by
    simp [hne.symm]
  have hw : c wt = counts wt - 1 := by simp [c, substitutedCounts, hne]
  have hm : c mt = counts mt + 1 := by simp [c, substitutedCounts]
  have hc (a : Fin 21) (ha : a ∈ s) : c a = counts a := by
    have h₁ := (Finset.mem_erase.mp ha).1
    have h₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [c, substitutedCounts, h₁, h₂]
  have hsum (f : Fin 21 → ℕ) : (∑ a, f a) = (∑ a ∈ s, f a) + f mt + f wt := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ wt), ← Finset.sum_erase_add _ _ hmem]
  have hprod (f : Fin 21 → ℕ) : (∏ a, f a) = (∏ a ∈ s, f a) * f mt * f wt := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ wt), ← Finset.prod_erase_mul _ _ hmem]
  have hc_total : ∑ a, c a = N := by
    rw [hsum c, Finset.sum_congr rfl hc, hw, hm, ← htotal, hsum counts]
    change s.sum counts + (counts mt + 1) + (counts wt - 1) = s.sum counts + counts mt + counts wt
    omega
  let D := (∏ a ∈ s, (counts a)!) * (counts mt)! * (counts wt - 1)!
  have hfact : (counts wt)! = counts wt * (counts wt - 1)! := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hwt), Nat.factorial_succ]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hwt)]
  have hbefore : (∏ a, (counts a)!) = D * counts wt := by
    rw [hprod, hfact]
    dsimp only [D]
    ac_rfl
  have hafter : (∏ a, (c a)!) = D * (counts mt + 1) := by
    rw [hprod, Finset.prod_congr rfl (fun a ha => congrArg Nat.factorial (hc a ha)), hw, hm,
      Nat.factorial_succ]
    dsimp only [D]
    ac_rfl
  have hbefore_spec := Nat.multinomial_spec Finset.univ counts
  have hafter_spec := Nat.multinomial_spec Finset.univ c
  rw [hbefore, htotal, mul_assoc] at hbefore_spec
  rw [hafter, hc_total, mul_assoc] at hafter_spec
  have hD : 0 < D := by dsimp [D]; positivity
  have hcancel := Nat.eq_of_mul_eq_mul_left hD (hafter_spec.trans hbefore_spec.symm)
  have hbefore_pos : 0 < (Nat.multinomial Finset.univ counts : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hafter_pos : 0 < (Nat.multinomial Finset.univ c : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hratio : (Nat.multinomial Finset.univ c : ℝ) / (Nat.multinomial Finset.univ counts : ℝ) =
      (counts wt : ℝ) / (counts mt + 1 : ℝ) := by
    apply (div_eq_div_iff hbefore_pos.ne' (by positivity)).2
    exact_mod_cast (mul_comm _ _).trans hcancel
  change Real.log (Nat.multinomial Finset.univ c : ℝ) -
    Real.log (Nat.multinomial Finset.univ counts : ℝ) = _
  rw [← Real.log_div hafter_pos.ne' hbefore_pos.ne', hratio]

/-- **Positive conservation score.** For a column with 21 symbol counts summing to `N`, a
substitution from a present source symbol `wt` to a distinct destination `mt` has positive
score exactly when the source count exceeds the destination count plus one. -/
theorem conservationScore_pos_iff (counts : Fin 21 → ℕ) {N : ℕ} (htotal : ∑ a, counts a = N)
    (wt mt : Fin 21) (hne : wt ≠ mt) (hwt : 0 < counts wt) :
    0 < conservationScore counts htotal wt mt hne hwt ↔ counts mt + 1 < counts wt := by
  rw [conservationScore_eq_log_ratio, Real.log_pos_iff (by positivity),
    lt_div_iff₀ (by positivity : 0 < (counts mt + 1 : ℝ)), one_mul]
  exact_mod_cast (Iff.rfl : counts mt + 1 < counts wt ↔ counts mt + 1 < counts wt)

private lemma counts_add_le_total (counts : Fin 21 → ℕ) {N : ℕ} (htotal : ∑ a, counts a = N)
    {wt mt : Fin 21} (hne : wt ≠ mt) : counts wt + counts mt ≤ N := by
  rw [← htotal, ← Finset.sum_pair hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- **Bounds on the conservation score.** For an alignment column with 21 symbol counts
summing to `N`, replacing one occurrence of a present symbol `wt` by a distinct symbol `mt`
has conservation score between `-ln N` and `ln N`, inclusive. -/
theorem conservationScore_bounds (counts : Fin 21 → ℕ) {N : ℕ} (htotal : ∑ a, counts a = N)
    (wt mt : Fin 21) (hne : wt ≠ mt) (hwt : 0 < counts wt) :
    -Real.log N ≤ conservationScore counts htotal wt mt hne hwt ∧
      conservationScore counts htotal wt mt hne hwt ≤ Real.log N := by
  rw [conservationScore_eq_log_ratio]
  have hsum := counts_add_le_total counts htotal hne
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : (counts mt + 1 : ℝ) ≤ N := by exact_mod_cast (show counts mt + 1 ≤ N by omega)
  have hw : (1 : ℝ) ≤ counts wt := by exact_mod_cast (Nat.succ_le_of_lt hwt)
  constructor
  · rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hN)
    apply (le_div_iff₀ (by positivity : 0 < (counts mt + 1 : ℝ))).2
    calc
      (N : ℝ)⁻¹ * (counts mt + 1 : ℝ) ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hN.le)
      _ = 1 := inv_mul_cancel₀ hN.ne'
      _ ≤ counts wt := hw
  · apply Real.log_le_log (by positivity)
    calc
      (counts wt : ℝ) / (counts mt + 1 : ℝ) ≤ counts wt :=
        div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
      _ ≤ N := by exact_mod_cast (show counts wt ≤ N by omega)

/-- **Upper equality case for conservation.** For an alignment column with 21 counts summing
to `N`, replacing one occurrence of a present symbol `wt` by a distinct symbol `mt` attains
`ln N` exactly when all `N` entries are `wt`. This implies that `mt` has count zero. -/
theorem conservationScore_eq_log_total_iff (counts : Fin 21 → ℕ) {N : ℕ}
    (htotal : ∑ a, counts a = N) (wt mt : Fin 21) (hne : wt ≠ mt) (hwt : 0 < counts wt) :
    conservationScore counts htotal wt mt hne hwt = Real.log N ↔ counts wt = N := by
  rw [conservationScore_eq_log_ratio]
  have hsum := counts_add_le_total counts htotal hne
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  constructor
  · intro h
    have hratio : (counts wt : ℝ) / (counts mt + 1 : ℝ) = N :=
      Real.strictMonoOn_log.injOn (show 0 < (counts wt : ℝ) / (counts mt + 1 : ℝ) by positivity)
        hN h
    have hmul := (div_eq_iff (by positivity : (counts mt + 1 : ℝ) ≠ 0)).mp hratio
    have hle : (N : ℝ) ≤ counts wt := by
      rw [hmul]
      exact le_mul_of_one_le_right hN.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hle' : N ≤ counts wt := by exact_mod_cast hle
    omega
  · intro h
    have hm : counts mt = 0 := by omega
    simp [h, hm]

end Domains.Biology.Omics.AlignmentColumnConservation
