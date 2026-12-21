/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoubleAscentDescent
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import MathlibExt.Combinatorics.Enumerative.AscentDescent213231
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ten classical statistics over permutations avoiding 213 and 231

`classicalStatGF` is the joint generating function of ten classical statistics over the
permutations avoiding a pair of length-three patterns, and `classicalStatGF_213_231` gives it
for the pair $213$, $231$ in closed form, after clearing denominators.

## Implementation notes

The first entry of a permutation avoiding $213$ and $231$ is its smallest or its largest value
(`Avoids213And231.apply_zero_eq_zero_or_last`), and removing it leaves such a permutation again
(`avoids213And231_decomposeFin'Symm`). Putting the smallest value in front adds an ascent and a
right-to-left minimum, raises the number of left-to-right maxima by one and resets that of the
left-to-right minima to one; it adds a double ascent or a peak according as the rest starts with
an ascent or a descent. Putting the largest value in front acts symmetrically. Splitting the sums
over the avoiders of each length by the first step (`sum_avoids213And231_eq_sum_add`), with the
factors of the left-to-right maxima and minima switched on or off, gives eight power series that
satisfy a linear system over $\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in $x$. Eliminating
them with `linear_combination` proves the identity.

## References

* Han, *Joint Distributions of 10 Classical Statistics over Permutations Avoiding Two Patterns
  of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 5 (not read; unverified).
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

@[expose] public section

/-- **Generating function of ten classical statistics over a pair of patterns.** For
permutations $\tau$ and $\rho$ of $\{0, 1, 2\}$, let $S_n(\tau, \rho)$ be the set of permutations
of $\{0, 1, \dots, n-1\}$ that contain neither $\tau$ nor $\rho$ as a classical pattern. The
generating function $F_{(\tau, \rho)}$ is the formal power series
$$F_{(\tau, \rho)} = \sum_{n \ge 0} \sum_{\sigma \in S_n(\tau, \rho)} x^n
p^{\mathrm{asc}(\sigma)} q^{\mathrm{des}(\sigma)} u^{\mathrm{lrmax}(\sigma)}
v^{\mathrm{rlmax}(\sigma)} s^{\mathrm{lrmin}(\sigma)} t^{\mathrm{rlmin}(\sigma)}
y^{\mathrm{dasc}(\sigma)} z^{\mathrm{ddes}(\sigma)} \ell^{\mathrm{pk}(\sigma)}
m^{\mathrm{vl}(\sigma)}$$
in $x$ with coefficients in the polynomial ring $\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$.
Here $\mathrm{asc}$ and $\mathrm{des}$ count ascents and descents, $\mathrm{lrmax}$ and
$\mathrm{rlmax}$ left-to-right and right-to-left maxima, $\mathrm{lrmin}$ and $\mathrm{rlmin}$
left-to-right and right-to-left minima, $\mathrm{dasc}$ and $\mathrm{ddes}$ double ascents and
double descents, and $\mathrm{pk}$ and $\mathrm{vl}$ peaks and valleys. The empty permutation
($n = 0$) contributes the constant term $1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(the g.f. `F_(τ,ρ)`). -/
public noncomputable def classicalStatGF (τ ρ : Equiv.Perm (Fin 3)) :
    PowerSeries (MvPolynomial (Fin 10) ℚ) :=
  PowerSeries.mk fun n => ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ¬ HasPattern σ τ ∧ ¬ HasPattern σ ρ),
      MvPolynomial.X 0 ^ permAscents σ * MvPolynomial.X 1 ^ permDescents σ *
        MvPolynomial.X 2 ^ permLeftToRightMaxCount σ *
        MvPolynomial.X 3 ^ permRightToLeftMaxCount σ *
        MvPolynomial.X 4 ^ permLeftToRightMinCount σ *
        MvPolynomial.X 5 ^ permRightToLeftMinCount σ *
        MvPolynomial.X 6 ^ permDoubleAscents σ * MvPolynomial.X 7 ^ permDoubleDescents σ *
        MvPolynomial.X 8 ^ permPeaks σ * MvPolynomial.X 9 ^ permValleys σ

end

namespace classicalStatGF_213_231

open Equiv.Perm

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-! ### The ten statistics after prepending the smallest or the largest value -/

-- `τ₀ σ` puts the smallest value in front of `σ`, `τₗ σ` the largest.
private noncomputable abbrev τ₀ {n : ℕ} (σ : Perm (n + 1)) : Perm (n + 2) :=
  decomposeFin'Symm 0 σ

private noncomputable abbrev τₗ {n : ℕ} (σ : Perm (n + 1)) : Perm (n + 2) :=
  decomposeFin'Symm (Fin.last (n + 1)) σ

-- The permutation starts with an ascent, respectively a descent.
private def Up {n : ℕ} (σ : Perm n) : Prop := ∃ h : 1 < n, σ ⟨0, by omega⟩ < σ ⟨1, h⟩

private def Down {n : ℕ} (σ : Perm n) : Prop := ∃ h : 1 < n, σ ⟨1, h⟩ < σ ⟨0, by omega⟩

private instance {n : ℕ} : DecidablePred (Up (n := n)) := fun σ => by
  unfold Up
  infer_instance

private instance {n : ℕ} : DecidablePred (Down (n := n)) := fun σ => by
  unfold Down
  infer_instance

private theorem lrmax_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permLeftToRightMaxCount (τ₀ σ) = permLeftToRightMaxCount σ + 1 := by
  rw [permLeftToRightMaxCount, Finset.card_filter, Fin.sum_univ_succ, permLeftToRightMaxCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, add_comm]

private theorem lrmax_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permLeftToRightMaxCount (τₗ σ) = 1 := by
  rw [permLeftToRightMaxCount, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.succAbove_last,
    not_lt_of_ge (Fin.le_last _)]

private theorem lrmin_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permLeftToRightMinCount (τ₀ σ) = 1 := by
  rw [permLeftToRightMinCount, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos]

private theorem lrmin_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permLeftToRightMinCount (τₗ σ) = permLeftToRightMinCount σ + 1 := by
  rw [permLeftToRightMinCount, Finset.card_filter, Fin.sum_univ_succ, permLeftToRightMinCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.succAbove_last,
    Fin.castSucc_lt_last, add_comm]

private theorem rlmax_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permRightToLeftMaxCount (τ₀ σ) = permRightToLeftMaxCount σ := by
  rw [permRightToLeftMaxCount, Finset.card_filter, Fin.sum_univ_succ, permRightToLeftMaxCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos]

private theorem rlmax_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permRightToLeftMaxCount (τₗ σ) = permRightToLeftMaxCount σ + 1 := by
  rw [permRightToLeftMaxCount, Finset.card_filter, Fin.sum_univ_succ, permRightToLeftMaxCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.succAbove_last,
    Fin.castSucc_lt_last, add_comm]

private theorem rlmin_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permRightToLeftMinCount (τ₀ σ) = permRightToLeftMinCount σ + 1 := by
  rw [permRightToLeftMinCount, Finset.card_filter, Fin.sum_univ_succ, permRightToLeftMinCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, add_comm]

private theorem rlmin_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permRightToLeftMinCount (τₗ σ) = permRightToLeftMinCount σ := by
  rw [permRightToLeftMinCount, Finset.card_filter, Fin.sum_univ_succ, permRightToLeftMinCount,
    Finset.card_filter]
  simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.succAbove_last,
    not_lt_of_ge (Fin.le_last _)]

private theorem peak_succ {n : ℕ} (p : Fin (n + 2)) (σ : Perm (n + 1)) (i : Fin (n + 1)) :
    IsPeakAt (decomposeFin'Symm p σ) i.succ ↔ IsPeakAt σ i := by
  simp [IsPeakAt, decomposeFin'Symm_mk_succ, Nat.add_one_le_iff]

private theorem valley_succ {n : ℕ} (p : Fin (n + 2)) (σ : Perm (n + 1)) (i : Fin (n + 1)) :
    IsValleyAt (decomposeFin'Symm p σ) i.succ ↔ IsValleyAt σ i := by
  simp [IsValleyAt, decomposeFin'Symm_mk_succ, Nat.add_one_le_iff]

private theorem dasc_zero_τ₀ {n : ℕ} (σ : Perm (n + 1)) : IsDoubleAscentAt (τ₀ σ) 0 ↔ Up σ := by
  change (∃ h : 0 + 2 < n + 2, (0 : Fin (n + 2)) < (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) ∧
      (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) <
        (0 : Fin (n + 2)).succAbove (σ ⟨1, by omega⟩)) ↔ ∃ h : 1 < n + 1, _
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

private theorem dasc_zero_τₗ {n : ℕ} (σ : Perm (n + 1)) : ¬ IsDoubleAscentAt (τₗ σ) 0 := by
  change ¬ ∃ h : 0 + 2 < n + 2, Fin.last (n + 1) < (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) ∧
      (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) <
        (Fin.last (n + 1)).succAbove (σ ⟨1, by omega⟩)
  simp [Fin.succAbove_last, not_lt_of_ge (Fin.le_last _)]

private theorem ddes_zero_τ₀ {n : ℕ} (σ : Perm (n + 1)) : ¬ IsDoubleDescentAt (τ₀ σ) 0 := by
  change ¬ ∃ h : 0 + 2 < n + 2, (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) < 0 ∧
      (0 : Fin (n + 2)).succAbove (σ ⟨1, by omega⟩) <
        (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩)
  simp

private theorem ddes_zero_τₗ {n : ℕ} (σ : Perm (n + 1)) : IsDoubleDescentAt (τₗ σ) 0 ↔ Down σ := by
  change (∃ h : 0 + 2 < n + 2, (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) < Fin.last (n + 1) ∧
      (Fin.last (n + 1)).succAbove (σ ⟨1, by omega⟩) <
        (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩)) ↔ ∃ h : 1 < n + 1, _
  simp [Fin.succAbove_last, Fin.castSucc_lt_last]

private theorem peak_zero_τ₀ {n : ℕ} (σ : Perm (n + 1)) : IsPeakAt (τ₀ σ) 0 ↔ Down σ := by
  change (∃ h : 0 + 2 < n + 2, (0 : Fin (n + 2)) < (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) ∧
      (0 : Fin (n + 2)).succAbove (σ ⟨1, by omega⟩) <
        (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩)) ↔ ∃ h : 1 < n + 1, _
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

private theorem peak_zero_τₗ {n : ℕ} (σ : Perm (n + 1)) : ¬ IsPeakAt (τₗ σ) 0 := by
  change ¬ ∃ h : 0 + 2 < n + 2, Fin.last (n + 1) < (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) ∧
      (Fin.last (n + 1)).succAbove (σ ⟨1, by omega⟩) <
        (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩)
  simp [Fin.succAbove_last, not_lt_of_ge (Fin.le_last _)]

private theorem valley_zero_τ₀ {n : ℕ} (σ : Perm (n + 1)) : ¬ IsValleyAt (τ₀ σ) 0 := by
  change ¬ ∃ h : 0 + 2 < n + 2, (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) < 0 ∧
      (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩) <
        (0 : Fin (n + 2)).succAbove (σ ⟨1, by omega⟩)
  simp

private theorem valley_zero_τₗ {n : ℕ} (σ : Perm (n + 1)) : IsValleyAt (τₗ σ) 0 ↔ Up σ := by
  change (∃ h : 0 + 2 < n + 2, (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) < Fin.last (n + 1) ∧
      (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) <
        (Fin.last (n + 1)).succAbove (σ ⟨1, by omega⟩)) ↔ ∃ h : 1 < n + 1, _
  simp [Fin.succAbove_last, Fin.castSucc_lt_last]

private theorem dasc_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permDoubleAscents (τ₀ σ) = permDoubleAscents σ + if Up σ then 1 else 0 := by
  rw [permDoubleAscents, Finset.card_filter, Fin.sum_univ_succ, permDoubleAscents,
    Finset.card_filter]
  simp only [isDoubleAscentAt_decomposeFin'Symm_succ, dasc_zero_τ₀, add_comm]

private theorem dasc_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permDoubleAscents (τₗ σ) = permDoubleAscents σ := by
  rw [permDoubleAscents, Finset.card_filter, Fin.sum_univ_succ, permDoubleAscents,
    Finset.card_filter]
  simp only [isDoubleAscentAt_decomposeFin'Symm_succ, dasc_zero_τₗ, ite_false, zero_add]

private theorem ddes_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permDoubleDescents (τ₀ σ) = permDoubleDescents σ := by
  rw [permDoubleDescents, Finset.card_filter, Fin.sum_univ_succ, permDoubleDescents,
    Finset.card_filter]
  simp only [isDoubleDescentAt_decomposeFin'Symm_succ, ddes_zero_τ₀, ite_false, zero_add]

private theorem ddes_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permDoubleDescents (τₗ σ) = permDoubleDescents σ + if Down σ then 1 else 0 := by
  rw [permDoubleDescents, Finset.card_filter, Fin.sum_univ_succ, permDoubleDescents,
    Finset.card_filter]
  simp only [isDoubleDescentAt_decomposeFin'Symm_succ, ddes_zero_τₗ, add_comm]

private theorem peaks_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    permPeaks (τ₀ σ) = permPeaks σ + if Down σ then 1 else 0 := by
  rw [permPeaks, Finset.card_filter, Fin.sum_univ_succ, permPeaks, Finset.card_filter]
  simp only [peak_succ, peak_zero_τ₀, add_comm]

private theorem peaks_τₗ {n : ℕ} (σ : Perm (n + 1)) : permPeaks (τₗ σ) = permPeaks σ := by
  rw [permPeaks, Finset.card_filter, Fin.sum_univ_succ, permPeaks, Finset.card_filter]
  simp only [peak_succ, peak_zero_τₗ, ite_false, zero_add]

private theorem valleys_τ₀ {n : ℕ} (σ : Perm (n + 1)) : permValleys (τ₀ σ) = permValleys σ := by
  rw [permValleys, Finset.card_filter, Fin.sum_univ_succ, permValleys, Finset.card_filter]
  simp only [valley_succ, valley_zero_τ₀, ite_false, zero_add]

private theorem valleys_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    permValleys (τₗ σ) = permValleys σ + if Up σ then 1 else 0 := by
  rw [permValleys, Finset.card_filter, Fin.sum_univ_succ, permValleys, Finset.card_filter]
  simp only [valley_succ, valley_zero_τₗ, add_comm]

/-! ### Weights and their sums over the avoiders -/

private abbrev R := MvPolynomial (Fin 10) ℚ

-- All factors except those of the left-to-right maxima and minima.
private noncomputable def core {n : ℕ} (σ : Perm n) : R :=
  MvPolynomial.X 0 ^ permAscents σ * MvPolynomial.X 1 ^ permDescents σ *
    MvPolynomial.X 3 ^ permRightToLeftMaxCount σ * MvPolynomial.X 5 ^ permRightToLeftMinCount σ *
    MvPolynomial.X 6 ^ permDoubleAscents σ * MvPolynomial.X 7 ^ permDoubleDescents σ *
    MvPolynomial.X 8 ^ permPeaks σ * MvPolynomial.X 9 ^ permValleys σ

-- The factors of the left-to-right maxima and minima are switched on by `a` and `b`.
private noncomputable def wt (a b : Bool) {n : ℕ} (σ : Perm n) : R :=
  core σ * (if a then MvPolynomial.X 2 ^ permLeftToRightMaxCount σ else 1) *
    (if b then MvPolynomial.X 4 ^ permLeftToRightMinCount σ else 1)

private noncomputable def uf (a : Bool) : R := if a then MvPolynomial.X 2 else 1

private noncomputable def sf (b : Bool) : R := if b then MvPolynomial.X 4 else 1

private theorem core_τ₀ {n : ℕ} (σ : Perm (n + 1)) :
    core (τ₀ σ) = MvPolynomial.X 0 * MvPolynomial.X 5 * core σ *
      ((if Up σ then MvPolynomial.X 6 else 1) * (if Down σ then MvPolynomial.X 8 else 1)) := by
  have ha : permAscents (τ₀ σ) = permAscents σ + 1 := by
    simp [permAscents_decomposeFin'Symm, Fin.succ_pos]
  have hd : permDescents (τ₀ σ) = permDescents σ := by simp [permDescents_decomposeFin'Symm]
  simp only [core, ha, hd, rlmax_τ₀, rlmin_τ₀, dasc_τ₀, ddes_τ₀, peaks_τ₀, valleys_τ₀, pow_add,
    pow_one]
  split_ifs <;> ring

private theorem core_τₗ {n : ℕ} (σ : Perm (n + 1)) :
    core (τₗ σ) = MvPolynomial.X 1 * MvPolynomial.X 3 * core σ *
      ((if Up σ then MvPolynomial.X 9 else 1) * (if Down σ then MvPolynomial.X 7 else 1)) := by
  have ha : permAscents (τₗ σ) = permAscents σ := by
    simp [permAscents_decomposeFin'Symm, Fin.succAbove_last, not_lt_of_ge (Fin.le_last _)]
  have hd : permDescents (τₗ σ) = permDescents σ + 1 := by
    simp [permDescents_decomposeFin'Symm, Fin.succAbove_last, Fin.castSucc_lt_last]
  simp only [core, ha, hd, rlmax_τₗ, rlmin_τₗ, dasc_τₗ, ddes_τₗ, peaks_τₗ, valleys_τₗ, pow_add,
    pow_one]
  split_ifs <;> ring

private theorem wt_τ₀ (a b : Bool) {n : ℕ} (σ : Perm (n + 1)) :
    wt a b (τ₀ σ) = MvPolynomial.X 0 * MvPolynomial.X 5 * uf a * sf b *
      ((if Up σ then MvPolynomial.X 6 else 1) * (if Down σ then MvPolynomial.X 8 else 1) *
        wt a false σ) := by
  cases a <;> cases b <;>
    simp only [wt, core_τ₀, lrmax_τ₀, lrmin_τ₀, uf, sf, pow_succ, Bool.false_eq_true,
      ite_true, ite_false] <;> ring

private theorem wt_τₗ (a b : Bool) {n : ℕ} (σ : Perm (n + 1)) :
    wt a b (τₗ σ) = MvPolynomial.X 1 * MvPolynomial.X 3 * uf a * sf b *
      ((if Up σ then MvPolynomial.X 9 else 1) * (if Down σ then MvPolynomial.X 7 else 1) *
        wt false b σ) := by
  cases a <;> cases b <;>
    simp only [wt, core_τₗ, lrmax_τₗ, lrmin_τₗ, uf, sf, pow_succ, Bool.false_eq_true,
      ite_true, ite_false] <;> ring

private noncomputable abbrev tot {n : ℕ} (f : Perm n → R) : R :=
  ∑ σ ∈ Finset.univ.filter Avoids213And231, f σ

private theorem up_τ₀ {n : ℕ} (σ : Perm (n + 1)) : Up (τ₀ σ) := by
  change ∃ h : 1 < n + 2, (0 : Fin (n + 2)) < (0 : Fin (n + 2)).succAbove (σ ⟨0, by omega⟩)
  exact ⟨by omega, by simp [Fin.succ_pos]⟩

private theorem not_up_τₗ {n : ℕ} (σ : Perm (n + 1)) : ¬ Up (τₗ σ) := by
  change ¬ ∃ h : 1 < n + 2, Fin.last (n + 1) < (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩)
  simp [Fin.succAbove_last, not_lt_of_ge (Fin.le_last _)]

private theorem down_τₗ {n : ℕ} (σ : Perm (n + 1)) : Down (τₗ σ) := by
  change ∃ h : 1 < n + 2, (Fin.last (n + 1)).succAbove (σ ⟨0, by omega⟩) < Fin.last (n + 1)
  exact ⟨by omega, by simp [Fin.succAbove_last, Fin.castSucc_lt_last]⟩

private theorem up_or_down {n : ℕ} (σ : Perm (n + 2)) : (Up σ ∧ ¬ Down σ) ∨ (Down σ ∧ ¬ Up σ) := by
  have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨⟨by omega, h⟩, fun ⟨_, h'⟩ => (lt_asymm h h').elim⟩
  · exact Or.inr ⟨⟨by omega, h⟩, fun ⟨_, h'⟩ => (lt_asymm h h').elim⟩

private theorem not_up_small {n : ℕ} (hn : n ≤ 1) (σ : Perm n) : ¬ Up σ := fun ⟨h, _⟩ => by omega

private theorem not_down_small {n : ℕ} (hn : n ≤ 1) (σ : Perm n) : ¬ Down σ :=
  fun ⟨h, _⟩ => by omega

private noncomputable def upT (a b : Bool) (n : ℕ) : R :=
  tot fun σ : Perm n => if Up σ then wt a b σ else 0

private noncomputable def dnT (a b : Bool) (n : ℕ) : R :=
  tot fun σ : Perm n => if Down σ then wt a b σ else 0

-- The weight of the permutation of length one.
private noncomputable def wtOne (a b : Bool) : R :=
  MvPolynomial.X 3 * MvPolynomial.X 5 * uf a * sf b

private theorem wt_one (a b : Bool) (σ : Perm 1) : wt a b σ = wtOne a b := by
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  have h1 : permAscents (1 : Perm 1) = 0 ∧ permDescents (1 : Perm 1) = 0 ∧
      permRightToLeftMaxCount (1 : Perm 1) = 1 ∧ permRightToLeftMinCount (1 : Perm 1) = 1 ∧
      permDoubleAscents (1 : Perm 1) = 0 ∧ permDoubleDescents (1 : Perm 1) = 0 ∧
      permPeaks (1 : Perm 1) = 0 ∧ permValleys (1 : Perm 1) = 0 ∧
      permLeftToRightMaxCount (1 : Perm 1) = 1 ∧ permLeftToRightMinCount (1 : Perm 1) = 1 := by
    decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h1
  cases a <;> cases b <;> simp [wt, core, wtOne, uf, sf, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

private theorem wt_zero (σ : Perm 0) : wt true true σ = 1 := by
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  have h1 : permAscents (1 : Perm 0) = 0 ∧ permDescents (1 : Perm 0) = 0 ∧
      permRightToLeftMaxCount (1 : Perm 0) = 0 ∧ permRightToLeftMinCount (1 : Perm 0) = 0 ∧
      permDoubleAscents (1 : Perm 0) = 0 ∧ permDoubleDescents (1 : Perm 0) = 0 ∧
      permPeaks (1 : Perm 0) = 0 ∧ permValleys (1 : Perm 0) = 0 ∧
      permLeftToRightMaxCount (1 : Perm 0) = 0 ∧ permLeftToRightMinCount (1 : Perm 0) = 0 := by
    decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h1
  simp [wt, core, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

private theorem avoids_small {n : ℕ} (hn : n ≤ 1) (σ : Perm n) : Avoids213And231 σ :=
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  fun i j _ hij _ => (hij.ne (Subsingleton.elim i j)).elim

-- Summing a weight against the factors of the first step.
private theorem tot_pair (a b : Bool) (n : ℕ) (c₁ c₂ : R) :
    tot (fun σ : Perm (n + 1) =>
        (if Up σ then c₁ else 1) * (if Down σ then c₂ else 1) * wt a b σ) =
      c₁ * upT a b (n + 1) + c₂ * dnT a b (n + 1) + if n = 0 then wtOne a b else 0 := by
  rcases n with _ | n
  · simp [upT, dnT, tot, Finset.filter_true_of_mem (fun σ _ => avoids_small le_rfl σ),
      not_up_small le_rfl, not_down_small le_rfl, wt_one]
  · have hpt (σ : Perm (n + 2)) :
        (if Up σ then c₁ else 1) * (if Down σ then c₂ else 1) * wt a b σ =
          c₁ * (if Up σ then wt a b σ else 0) + c₂ * (if Down σ then wt a b σ else 0) := by
      rcases up_or_down σ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
    simp only [hpt, upT, dnT, tot, Finset.sum_add_distrib, Finset.mul_sum]
    simp

private theorem upT_succ_succ (a b : Bool) (n : ℕ) :
    upT a b (n + 2) = MvPolynomial.X 0 * MvPolynomial.X 5 * uf a * sf b *
      (MvPolynomial.X 6 * upT a false (n + 1) + MvPolynomial.X 8 * dnT a false (n + 1) +
        if n = 0 then wtOne a false else 0) := by
  rw [upT, tot, sum_avoids213And231_eq_sum_add, ← tot_pair, tot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [up_τ₀, not_up_τₗ, ite_true, ite_false, add_zero, wt_τ₀]

private theorem dnT_succ_succ (a b : Bool) (n : ℕ) :
    dnT a b (n + 2) = MvPolynomial.X 1 * MvPolynomial.X 3 * uf a * sf b *
      (MvPolynomial.X 9 * upT false b (n + 1) + MvPolynomial.X 7 * dnT false b (n + 1) +
        if n = 0 then wtOne false b else 0) := by
  rw [dnT, tot, sum_avoids213And231_eq_sum_add, ← tot_pair, tot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [show ¬ Down (τ₀ σ) by simp [Down], down_τₗ, ite_true, ite_false, zero_add, wt_τₗ]

private theorem upT_small (a b : Bool) {n : ℕ} (hn : n ≤ 1) : upT a b n = 0 := by
  simp [upT, tot, not_up_small hn]

private theorem dnT_small (a b : Bool) {n : ℕ} (hn : n ≤ 1) : dnT a b n = 0 := by
  simp [dnT, tot, not_down_small hn]

/-! ### The generating functions -/

open PowerSeries

private noncomputable def GU (a b : Bool) : PowerSeries R := mk (upT a b)

private noncomputable def GD (a b : Bool) : PowerSeries R := mk (dnT a b)

private theorem GU_eq (a b : Bool) :
    GU a b = C (MvPolynomial.X 0 * MvPolynomial.X 5 * uf a * sf b) * (X *
      (C (MvPolynomial.X 6) * GU a false + C (MvPolynomial.X 8) * GD a false +
        C (wtOne a false) * X)) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n
  · simp [GU, upT_small]
  · simp [GU, GD, upT_small, dnT_small, coeff_C_mul, mul_assoc]
  · rw [GU, coeff_mk, upT_succ_succ, coeff_C_mul, coeff_succ_X_mul]
    simp [GU, GD, coeff_C_mul, coeff_C]

private theorem GD_eq (a b : Bool) :
    GD a b = C (MvPolynomial.X 1 * MvPolynomial.X 3 * uf a * sf b) * (X *
      (C (MvPolynomial.X 9) * GU false b + C (MvPolynomial.X 7) * GD false b +
        C (wtOne false b) * X)) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n
  · simp [GD, dnT_small]
  · simp [GU, GD, upT_small, dnT_small, coeff_C_mul, mul_assoc]
  · rw [GD, coeff_mk, dnT_succ_succ, coeff_C_mul, coeff_succ_X_mul]
    simp [GU, GD, coeff_C_mul, coeff_C]

private noncomputable abbrev F := classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])

private theorem coeff_F (n : ℕ) : coeff n F = tot (fun σ : Perm n => wt true true σ) := by
  simp only [F, classicalStatGF, coeff_mk, tot, avoids213And231_iff]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [wt, core, ite_true]
  ring

private theorem F_eq : F = 1 + C (wtOne true true) * X + GU true true + GD true true := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_F]
  rcases n with _ | _ | n
  · simp [tot, Finset.filter_true_of_mem (fun σ _ => avoids_small (Nat.zero_le 1) σ), wt_zero,
      GU, GD, upT_small, dnT_small]
  · simp [tot, Finset.filter_true_of_mem (fun σ _ => avoids_small le_rfl σ), wt_one, GU, GD,
      upT_small, dnT_small]
  · have hpt (σ : Perm (n + 2)) :
        wt true true σ = (if Up σ then wt true true σ else 0) +
          (if Down σ then wt true true σ else 0) := by
      rcases up_or_down σ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, GU, GD, coeff_mk,
      show n + 1 + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 1 by omega, ite_false, mul_zero, zero_add]
    rw [upT, dnT, tot, tot, tot, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => hpt σ

end classicalStatGF_213_231

open classicalStatGF_213_231

-- Keep the default bijectivity proofs for the patterns inline in the statement.
set_option backward.proofsInPublic true in
/-- **Ten classical statistics over permutations avoiding $213$ and $231$.** Let $F$ be the
joint generating function of the ten classical statistics over the permutations avoiding both
patterns $213$ and $231$: a formal power series in $x$ over
$\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in which $x$ marks the length and
$p, q, u, v, s, t, y, z, \ell, m$ mark the numbers of ascents, descents, left-to-right maxima,
right-to-left maxima, left-to-right minima, right-to-left minima, double ascents, double
descents, peaks and valleys, respectively. Then
$(1 - ptuxy)(1 - qsvxz)\bigl((1 - ptxy)(1 - qvxz) - \ell mpqtvx^2\bigr)\, F$ equals
$$
svx\Bigl(qz(qvxz - 1) + p^2t^3u^2x^2y\bigl(\ell(m - 1)qvx - (y - 1)(qvxz - 1)\bigr) +
t\bigl(u(1 - qvxz)(1 + pqxyz) + pqxz(\ell mqvx + y - qvxyz)\bigr) -
pt^2ux\bigl(-\ell quvx - u(y - 1)(qvxz - 1) + (1 + pqxyz)(\ell mqvx + y - qvxyz)\bigr)\Bigr) -
qs^2tuv^2x^2\Bigl(mptx(ptuxy - 1)\bigl(1 + (\ell - 1)qvxz\bigr) -
(ptxy - 1)\bigl((1 - z)(qvxz - 1) +
ptux\bigl(z(1 + \ell qvx - qvxz) + y(z - 1)(qvxz - 1)\bigr)\bigr)\Bigr) +
(ptuxy - 1)\bigl(\ell mpqtvx^2 - (1 - ptxy)(1 - qvxz)\bigr).
$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 5
(`integers-2026-A18-thm-5`). -/
public theorem classicalStatGF_213_231 :
    let x : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.X
    let p : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    let u : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 2)
    let v : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 3)
    let s : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 4)
    let t : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 5)
    let y : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 6)
    let z : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 7)
    let ℓ : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 8)
    let m : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 9)
    ((1 - p * t * u * x * y) * (1 - q * s * v * x * z) * ((1 - p * t * x * y) * (1 - q * v * x * z)
        - ℓ * m * p * q * t * v * x ^ 2)) *
        classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) =
      s * v * x * (q * z * (q * v * x * z - 1) + p ^ 2 * t ^ 3 * u ^ 2 * x ^ 2 * y * (ℓ * (m - 1) *
        q * v * x - (y - 1) * (q * v * x * z - 1)) + t * (u * (1 - q * v * x * z) * (1 + p * q * x *
        y * z) + p * q * x * z * (ℓ * m * q * v * x + y - q * v * x * y * z)) - p * t ^ 2 * u * x *
        (-ℓ * q * u * v * x - u * (y - 1) * (q * v * x * z - 1) + (1 + p * q * x * y * z) * (ℓ * m *
        q * v * x + y - q * v * x * y * z))) - q * s ^ 2 * t * u * v ^ 2 * x ^ 2 * (m * p * t * x *
        (p * t * u * x * y - 1) * (1 + (ℓ - 1) * q * v * x * z) - (p * t * x * y - 1) * ((1 - z) *
        (q * v * x * z - 1) + p * t * u * x * (z * (1 + ℓ * q * v * x - q * v * x * z) + y * (z - 1)
        * (q * v * x * z - 1)))) + (p * t * u * x * y - 1) * (ℓ * m * p * q * t * v * x ^ 2 - (1 - p
        * t * x * y) * (1 - q * v * x * z)) := by
  dsimp only
  have eUtt := GU_eq true true
  have eDtt := GD_eq true true
  have eUtf := GU_eq true false
  have eDtf := GD_eq true false
  have eUft := GU_eq false true
  have eDft := GD_eq false true
  have eUff := GU_eq false false
  have eDff := GD_eq false false
  have eF := F_eq
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eUtt
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eDtt
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eUtf
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eDtf
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eUft
  simp only [uf, sf, wtOne, ite_true, ite_false, Bool.false_eq_true, mul_one, map_mul] at eDft
  simp only [uf, sf, wtOne, ite_false, Bool.false_eq_true, mul_one, map_mul] at eUff
  simp only [uf, sf, wtOne, ite_false, Bool.false_eq_true, mul_one, map_mul] at eDff
  simp only [uf, sf, wtOne, ite_true, map_mul] at eF
  rw [show classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) = F from rfl, eF]
  set x : PowerSeries R := PowerSeries.X
  set p : PowerSeries R := PowerSeries.C (MvPolynomial.X 0)
  set q : PowerSeries R := PowerSeries.C (MvPolynomial.X 1)
  set u : PowerSeries R := PowerSeries.C (MvPolynomial.X 2)
  set v : PowerSeries R := PowerSeries.C (MvPolynomial.X 3)
  set s : PowerSeries R := PowerSeries.C (MvPolynomial.X 4)
  set t : PowerSeries R := PowerSeries.C (MvPolynomial.X 5)
  set y : PowerSeries R := PowerSeries.C (MvPolynomial.X 6)
  set z : PowerSeries R := PowerSeries.C (MvPolynomial.X 7)
  set ℓ : PowerSeries R := PowerSeries.C (MvPolynomial.X 8)
  set m : PowerSeries R := PowerSeries.C (MvPolynomial.X 9)
  linear_combination
    (1 - p * t * u * x * y) * (1 - q * s * v * x * z) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) * eUtt +
      (1 - p * t * u * x * y) * (1 - q * s * v * x * z) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) * eDtt +
      (1 - q * s * v * x * z) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) *
          (p * t * u * s * x * y) * eUtf +
      (1 - q * s * v * x * z) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) *
          (p * t * u * s * x * ℓ) * eDtf +
      (1 - p * t * u * x * y) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) *
          (q * v * u * s * x * m) * eUft +
      (1 - p * t * u * x * y) *
        ((1 - p * t * x * y) * (1 - q * v * x * z) - ℓ * m * p * q * t * v * x ^ 2) *
          (q * v * u * s * x * z) * eDft +
      ((1 - q * v * x * z) *
          ((1 - q * s * v * x * z) * (p * t * u * s * x * ℓ) * (q * v * u * x * m) +
            (1 - p * t * u * x * y) * (q * v * u * s * x * m) * (p * t * s * x * y)) +
        q * v * x * m *
          ((1 - q * s * v * x * z) * (p * t * u * s * x * ℓ) * (q * v * u * x * z) +
            (1 - p * t * u * x * y) * (q * v * u * s * x * m) * (p * t * s * x * ℓ))) * eUff +
      (p * t * x * ℓ *
          ((1 - q * s * v * x * z) * (p * t * u * s * x * ℓ) * (q * v * u * x * m) +
            (1 - p * t * u * x * y) * (q * v * u * s * x * m) * (p * t * s * x * y)) +
        (1 - p * t * x * y) *
          ((1 - q * s * v * x * z) * (p * t * u * s * x * ℓ) * (q * v * u * x * z) +
            (1 - p * t * u * x * y) * (q * v * u * s * x * m) * (p * t * s * x * ℓ))) * eDff

end MetaMathlibExt
