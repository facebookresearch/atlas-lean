/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionEnds
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardValleylessTielessParkingFunction
public import MathlibExt.Combinatorics.FineNumber
import Mathlib.Tactic.NormNum

/-!
# Peakless-tieless parking functions with first entry below the last

This module proves `MetaMathlibExt.card_peakless_tieless_first_lt_last`: the peakless-tieless
parking functions of length `n + 1` whose first entry is below the last are counted by the
Fine number `F(n + 1)`.

For `n = 0` both sides vanish. For `n ≥ 1`, prepending `1` maps the valleyless-tieless parking
functions of length `n` onto those of length `n + 1` starting at `1` and ending above `1`;
flicking around the largest entry maps these onto the peakless-tieless parking functions of
length `n + 1` with first entry above the last, and reversal exchanges the two strict endpoint
inequalities. The count of valleyless-tieless parking functions of length `n` is `F(n + 1)`.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 41.
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- `w` has no ties. -/
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
/-- `w` has no peaks. -/
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
/-- `w` has no valleys. -/
local notation "NoValleys" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w j < w i ∧ w j < w k)

set_option quotPrecheck false in
/-- The peakless-tieless parking functions `PTPF_n`. -/
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

set_option quotPrecheck false in
/-- The valleyless-tieless parking functions `VTPF_n`. -/
local notation "vtpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoValleys f)
    Finset.univ

set_option quotPrecheck false in
/-- Number of `α ∈ PTPF_m` whose first and last entries satisfy `r`. -/
local notation "ptpfEnds" m:max r:max =>
  ((ptpfSet m).filter (fun f => ∃ i j : Fin m, i.val = 0 ∧ j.val + 1 = m ∧ r (f i) (f j))).card

section Helpers

private lemma ends_succ (n : ℕ) (r : Fin (n + 1) → Fin (n + 1) → Prop) [DecidableRel r] :
    ptpfEnds (n + 1) r =
      ((ptpfSet (n + 1)).filter (fun f => r (f 0) (f (Fin.last n)))).card := by
  congr 1
  ext f
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨0, Fin.last n, rfl, rfl, h⟩⟩
  rintro ⟨i, j, hi, hj, h⟩
  have hi0 : i = 0 := Fin.ext hi
  have hjn : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
  simpa only [hi0, hjn] using h

private lemma ends_eq_valleyless_card (n : ℕ) (hn : 1 ≤ n) :
    ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) = (vtpfSet n).card := by
  classical
  obtain ⟨φ, _, hφ⟩ := valleyless_tieless_flick_bijOn n
  have hbij := hφ.comp (valleyless_tieless_prepend_one_bijOn n hn)
  have hcard : (vtpfSet n).card =
      ((ptpfSet (n + 1)).filter (fun f => f (Fin.last n) < f 0)).card :=
    Set.BijOn.finsetCard_eq _ (by simpa only [Finset.coe_filter] using hbij)
  rw [hcard, ← ends_succ n (fun a b => b < a)]
  exact (peakless_tieless_ends_card n).2.symm

end Helpers

/-- **Peakless-tieless parking functions with first entry below the last.** For every
$n \in \mathbb{N}$, the number of parking functions $(a_1, \dots, a_{n+1})$ of length $n + 1$
with no ties (no $i$ with $a_i = a_{i+1}$), no peaks (no $i$ with $a_{i-1} < a_i$ and
$a_i > a_{i+1}$) and $a_1 < a_{n+1}$ is the Fine number $F(n + 1)$, indexed from $0$ so that
$F(0) = 1$.

In the indexing of OEIS A000957, $F(n + 1)$ is the term of index $n + 2$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 41
(`jis-2024-24.8.6-thm-41`). -/
public theorem card_peakless_tieless_first_lt_last (n : ℕ) :
    ((ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) : ℕ) : ℚ) = fineNumber (n + 1) := by
  cases n with
  | zero =>
    have hcard : ptpfEnds 1 (fun a b : Fin 1 => a < b) = 0 := by decide
    rw [hcard]
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  | succ n =>
    rw [ends_eq_valleyless_card (n + 1) (by omega)]
    exact card_valleyless_tieless_parkingFunction (n + 1) (by omega)

end

end MetaMathlibExt
