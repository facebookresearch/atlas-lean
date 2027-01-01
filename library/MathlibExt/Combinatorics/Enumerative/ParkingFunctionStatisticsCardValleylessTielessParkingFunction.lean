/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
public import MathlibExt.Combinatorics.FineNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessParkingFunctionTiesEqSubTwo

/-!
# Valleyless-tieless parking functions and Fine numbers

The prepend and flick bijections reduce the count of valleyless-tieless parking functions
of positive length to endpoint counts of peakless-tieless parking functions. Those counts
and the explicit Fine-number sum satisfy the same recurrence with Catalan numbers.

The same reduction proves `MetaMathlibExt.card_peakless_tieless_first_lt_last`: for every `n`, the
peakless-tieless parking functions of length `n + 1` whose first entry is below the last are
counted by the Fine number `F(n + 1)`. For `n = 0` both sides vanish. For `n ≥ 1`, prepending `1`
and flicking around the largest entry map the valleyless-tieless parking functions of length `n`
bijectively onto the peakless-tieless ones of length `n + 1` with first entry above the last, and
reversal exchanges the two strict endpoint inequalities.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6 (arXiv:2312.16786).
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
local notation "NoValleys" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w j < w i ∧ w j < w k)

set_option quotPrecheck false in
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

set_option quotPrecheck false in
local notation "vtpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoValleys f)
    Finset.univ

set_option quotPrecheck false in
local notation "ptpfEnds" m:max r:max =>
  ((ptpfSet m).filter (fun f => ∃ i j : Fin m, i.val = 0 ∧ j.val + 1 = m ∧ r (f i) (f j))).card

private lemma choose_down (m i : ℕ) (hi : i < m) :
    (Nat.choose (2 * m) (m - (i + 1)) : ℚ) * (m + i + 1) =
      (Nat.choose (2 * m) (m - i) : ℚ) * ((m : ℚ) - i) := by
  have h := Nat.choose_succ_right_eq (2 * m) (m - (i + 1))
  rw [show m - (i + 1) + 1 = m - i by omega,
    show 2 * m - (m - (i + 1)) = m + i + 1 by omega] at h
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at hq
  rw [Nat.cast_sub hi.le] at hq
  exact hq.symm
private lemma choose_up_two (m i : ℕ) (hi : i ≤ m) :
    (Nat.choose (2 * (m + 1)) (m - i) : ℚ) =
      (Nat.choose (2 * m) (m - i) : ℚ) * (2 * m + 1) * (2 * m + 2) /
        (((m : ℚ) + i + 1) * (m + i + 2)) := by
  have h₁ := Nat.choose_mul_succ_eq (2 * m) (m - i)
  have h₂ := Nat.choose_mul_succ_eq (2 * m + 1) (m - i)
  rw [show 2 * m + 1 - (m - i) = m + i + 1 by omega] at h₁
  rw [show 2 * m + 1 + 1 - (m - i) = m + i + 2 by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h₂
  have hq₁ := congrArg (fun k : ℕ => (k : ℚ)) h₁
  have hq₂ := congrArg (fun k : ℕ => (k : ℚ)) h₂
  push_cast at hq₁ hq₂
  have hne₁ : (m : ℚ) + i + 1 ≠ 0 := by positivity
  have hne₂ : (m : ℚ) + i + 2 ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero hne₁ hne₂)).2
  calc
    _ = ((Nat.choose (2 * (m + 1)) (m - i) : ℚ) * (m + i + 2)) *
        (m + i + 1) := by ring
    _ = ((Nat.choose (2 * m + 1) (m - i) : ℚ) * (2 * m + 2)) *
        (m + i + 1) := by rw [← hq₂]; ring
    _ = ((Nat.choose (2 * m + 1) (m - i) : ℚ) * (m + i + 1)) *
        (2 * m + 2) := by ring
    _ = _ := by rw [← hq₁]
private def fineAntidifference (m i : ℕ) : ℚ :=
  (-2 : ℚ) ^ i * (Nat.choose (2 * m) (m - i) : ℚ) *
    ((i : ℚ) ^ 2 + (3 * m + 1) * i + m) / ((m : ℚ) * (m + i + 1))
private lemma fine_difference (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    2 / ((m : ℚ) + 1) * ((-2 : ℚ) ^ i * (i + 1) *
      (Nat.choose (2 * (m + 1)) (m - i) : ℚ)) +
      1 / (m : ℚ) * ((-2 : ℚ) ^ i * (i + 1) *
        (Nat.choose (2 * m) (m - 1 - i) : ℚ)) =
      fineAntidifference m i - fineAntidifference m (i + 1) := by
  rw [show m - 1 - i = m - (i + 1) by omega, choose_up_two m i hi.le]
  have hdown := choose_down m i hi
  have hne : (m : ℚ) + i + 1 ≠ 0 := by positivity
  have hchoose : (Nat.choose (2 * m) (m - (i + 1)) : ℚ) =
      (Nat.choose (2 * m) (m - i) : ℚ) * ((m : ℚ) - i) / (m + i + 1) :=
    (eq_div_iff hne).2 hdown
  simp only [fineAntidifference, Nat.cast_add, Nat.cast_one, pow_succ, hchoose]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + i + 1 + 1 ≠ 0 := by positivity
  field_simp [hm0, hm1, hne, hm2]
  ring
private lemma fine_recurrence (m : ℕ) (hm : 0 < m) :
    2 * fineNumber m + fineNumber (m - 1) = (catalan m : ℚ) := by
  have htel := Finset.sum_range_sub' (fun i => fineAntidifference m i) m
  have hsumdiff := Finset.sum_congr (s₁ := Finset.range m) rfl
    (fun i hi => fine_difference m i hm (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumdiff
  rw [htel] at hsumdiff
  have hbase : fineAntidifference m 0 =
      (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) := by
    simp only [fineAntidifference, pow_zero, Nat.cast_zero, mul_zero, add_zero,
      Nat.sub_zero, one_mul]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
    ring
  have hend : fineAntidifference m m = 2 * (-2 : ℚ) ^ m := by
    simp only [fineAntidifference, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hne : (m : ℚ) + m + 1 ≠ 0 := by positivity
    field_simp [hm0, hne]
    ring
  rw [hbase, hend] at hsumdiff
  have hcat : (catalan m : ℚ) = (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) := by
    apply (eq_div_iff (by positivity : (m : ℚ) + 1 ≠ 0)).2
    have h := congrArg (fun k : ℕ => (k : ℚ)) (succ_mul_catalan_eq_centralBinom m)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.centralBinom, mul_comm] using h
  rw [fineNumber, fineNumber, show m - 1 + 1 = m by omega,
    Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel, hcat]
  calc
    _ = (2 / ((m : ℚ) + 1) * ∑ i ∈ Finset.range m,
          (-2 : ℚ) ^ i * (i + 1) * (Nat.choose (2 * (m + 1)) (m - i) : ℚ)) +
        (1 / (m : ℚ) * ∑ i ∈ Finset.range m,
          (-2 : ℚ) ^ i * (i + 1) * (Nat.choose (2 * m) (m - 1 - i) : ℚ)) +
        2 * (-2 : ℚ) ^ m := by
      have hne : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    _ = _ := by rw [hsumdiff]; ring
private lemma ends_succ (n : ℕ) (r : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel r] :
    ptpfEnds (n + 1) r =
      ((ptpfSet (n + 1)).filter (fun f => r (f 0) (f (Fin.last n)))).card := by
  refine congrArg Finset.card (Finset.filter_congr fun f _ =>
    ⟨?_, fun h => ⟨0, Fin.last n, rfl, rfl, h⟩⟩)
  rintro ⟨i, j, hi, hj, h⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = Fin.last n := Fin.ext (Nat.succ.inj hj)
  exact h
private lemma ends_recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) +
      ptpfEnds n (fun a b : Fin n => a < b) = catalan (n + 1) := by
  have he := (peakless_tieless_ends_card n).1 hn
  have hg := (peakless_tieless_ends_card n).2
  have hpart (s : Finset (Fin (n + 1) → Fin (n + 1))) :
      (s.filter (fun f => f 0 < f (Fin.last n))).card +
        (s.filter (fun f => f 0 = f (Fin.last n))).card +
          (s.filter (fun f => f (Fin.last n) < f 0)).card = s.card := by
    simp only [Finset.card_filter, Finset.card_eq_sum_ones s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rcases lt_trichotomy (f 0) (f (Fin.last n)) with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have hcard := hpart (ptpfSet (n + 1))
  rw [← ends_succ n (fun a b => a < b), ← ends_succ n (fun a b => a = b),
    ← ends_succ n (fun a b => b < a), card_peakless_tieless_parkingFunction (n + 1) (by omega)]
    at hcard
  beta_reduce at he hg ⊢
  omega
private lemma ends_eq_fine (n : ℕ) (hn : 1 ≤ n) :
    (ptpfEnds n (fun a b : Fin n => a < b) : ℚ) = fineNumber n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hcard : ptpfEnds 1 (fun a b : Fin 1 => a < b) = 0 := by decide
    rw [hcard]
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  | succ n hn ih =>
    have hcount := congrArg (fun k : ℕ => (k : ℚ)) (ends_recurrence n hn)
    have hnumber := fine_recurrence (n + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih] at hcount
    rw [Nat.add_sub_cancel] at hnumber
    linarith
private lemma valleyless_card_eq_ends (n : ℕ) (hn : 1 ≤ n) :
    (vtpfSet n).card = ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) := by
  classical
  obtain ⟨φ, _, hφ⟩ := valleyless_tieless_flick_bijOn n
  have hbij := hφ.comp (valleyless_tieless_prepend_one_bijOn n hn)
  have hcard : (vtpfSet n).card =
      ((ptpfSet (n + 1)).filter (fun f => f (Fin.last n) < f 0)).card := by
    exact Set.BijOn.finsetCard_eq _ (by simpa only [Finset.coe_filter] using hbij)
  rw [hcard, ← ends_succ n (fun a b => b < a)]
  exact (peakless_tieless_ends_card n).2

private lemma ends_eq_valleyless_card (n : ℕ) (hn : 1 ≤ n) :
    ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) = (vtpfSet n).card :=
  (valleyless_card_eq_ends n hn).symm

/-- **Valleyless-tieless parking functions are counted by the Fine numbers.** Write a parking
function $f$ of length $n$ as the sequence $(a_1, \dots, a_n)$ with $a_j = f(j-1) + 1$. It is
valleyless-tieless if there is no $j$ with $a_{j-1} > a_j < a_{j+1}$ (a valley) and no $j$ with
$a_j = a_{j+1}$ (a tie). For every $n \ge 1$, the number of valleyless-tieless parking functions
of length $n$ is the Fine number $F(n+1)$, where the Fine numbers are indexed from $0$ with
$F(0) = 1$; for $n = 1, \dots, 5$ these counts are $1, 2, 6, 18, 57$.

In the offset-0 indexing of OEIS A000957 ($0, 1, 0, 1, 2, 6, 18, \dots$), $F(n+1)$ is the term
of index $n + 2$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 33
(`jis-2024-24.8.6-thm-33`). -/
public theorem card_valleyless_tieless_parkingFunction (n : ℕ) (hn : 1 ≤ n) :
    (((vtpfSet n).card : ℕ) : ℚ) = fineNumber (n + 1) := by
  rw [valleyless_card_eq_ends n hn]
  exact ends_eq_fine (n + 1) (by omega)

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
