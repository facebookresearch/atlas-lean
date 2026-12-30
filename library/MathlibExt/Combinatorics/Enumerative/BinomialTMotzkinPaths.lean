/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

section
open scoped BigOperators
namespace MetaMathlibExt
private abbrev binomialTMotzkinStep (t : ℕ) := Σ k : Fin (t + 1), Fin (Nat.choose t k)
private abbrev binomialTMotzkinHeight (t : ℕ) : binomialTMotzkinStep t → ℤ :=
  fun s => 1 - (s.1 : ℤ)
private noncomputable def binomialTMotzkinCount (t n : ℕ) (h : ℤ) : ℕ :=
  Fintype.card {p : Fin n → binomialTMotzkinStep t //
    (∀ m : Fin (n + 1),
      0 ≤ ∑ i : Fin n, if i.1 < m.1 then binomialTMotzkinHeight t (p i) else 0) ∧
    ∑ i : Fin n, binomialTMotzkinHeight t (p i) = h}

private theorem binomialTMotzkinCount_zero (t : ℕ) (h : ℤ) :
    binomialTMotzkinCount t 0 h = if h = 0 then 1 else 0 := by
  unfold binomialTMotzkinCount
  by_cases hh : h = 0
  · subst hh; simp
  · simp [hh, eq_comm]

private theorem binomialTMotzkinCount_of_neg (t n : ℕ) (h : ℤ) (hh : h < 0) :
    binomialTMotzkinCount t n h = 0 := by
  unfold binomialTMotzkinCount
  rw [Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨p, hpref, htot⟩
  have hlast := hpref (Fin.last n)
  have heq : (∑ i : Fin n, if i.1 < (Fin.last n).1 then binomialTMotzkinHeight t (p i) else 0)
      = ∑ i : Fin n, binomialTMotzkinHeight t (p i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.1 < (Fin.last n).1 := by
      rw [Fin.val_last]; exact i.isLt
    rw [ite_eq_left hi]
  rw [heq, htot] at hlast
  omega

private theorem binomialTMotzkinCount_of_gt (t n : ℕ) (h : ℤ) (hh : (n : ℤ) < h) :
    binomialTMotzkinCount t n h = 0 := by
  unfold binomialTMotzkinCount
  rw [Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨p, _, htot⟩
  have hle : ∑ i : Fin n, binomialTMotzkinHeight t (p i) ≤ (n : ℤ) := by
    calc ∑ i : Fin n, binomialTMotzkinHeight t (p i)
        ≤ Finset.card (Finset.univ : Finset (Fin n)) • (1 : ℤ) := by
          apply Finset.sum_le_card_nsmul
          intro i _
          change (1 : ℤ) - ((p i).1 : ℤ) ≤ 1
          have hnn : (0 : ℤ) ≤ (((p i).1 : ℤ)) := by positivity
          omega
      _ = (n : ℤ) := by simp
  omega

private theorem snoc_total (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) :
    ∑ i : Fin (n + 1), binomialTMotzkinHeight t
        (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i)
      = (∑ i : Fin n, binomialTMotzkinHeight t (q i)) + binomialTMotzkinHeight t s := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem snoc_prefix_castSucc (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) (m' : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i.1 < (Fin.castSucc m').1
      then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else 0)
      = ∑ i : Fin n, if i.1 < m'.1 then binomialTMotzkinHeight t (q i) else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last]
  have hle : m'.val ≤ n := Nat.le_of_lt_succ m'.isLt
  rw [ite_eq_right (by omega)]
  simp

private theorem snoc_prefix_last (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) :
    (∑ i : Fin (n + 1), if i.1 < (Fin.last (n + 1)).1
      then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else 0)
      = ∑ i : Fin (n + 1), binomialTMotzkinHeight t
          (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) := by
  rw [Fin.val_last]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.1 < n + 1 := i.isLt
  rw [ite_eq_left hi]

private theorem snoc_pred_iff (t n : ℕ) (h : ℤ) (hh : 0 ≤ h)
    (q : Fin n → binomialTMotzkinStep t) (s : binomialTMotzkinStep t) :
    ((∀ m : Fin (n + 1 + 1),
        0 ≤ ∑ i : Fin (n + 1), if i.1 < m.1
          then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else
              0)
      ∧ ∑ i : Fin (n + 1), binomialTMotzkinHeight t
          (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) = h)
    ↔ ((∀ m' : Fin (n + 1),
        0 ≤ ∑ i : Fin n, if i.1 < m'.1 then binomialTMotzkinHeight t (q i) else 0)
      ∧ ∑ i : Fin n, binomialTMotzkinHeight t (q i) = h - binomialTMotzkinHeight t s) := by
  rw [Fin.forall_fin_succ']
  constructor
  · rintro ⟨⟨hpref, hlast⟩, htot⟩
    rw [snoc_total] at htot
    refine ⟨?_, by omega⟩
    intro m'
    have h2 := hpref m'
    rwa [snoc_prefix_castSucc] at h2
  · rintro ⟨hpref, htot⟩
    have htot' : ∑ i : Fin (n + 1),
        binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) = h := by
      rw [snoc_total]
      omega
    refine ⟨⟨?_, ?_⟩, htot'⟩
    · intro m'
      have h2 := hpref m'
      rwa [snoc_prefix_castSucc]
    · rw [snoc_prefix_last, htot']
      exact hh

private theorem binomialTMotzkinCount_succ (t n : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    binomialTMotzkinCount t (n + 1) h
      = ∑ s : binomialTMotzkinStep t, binomialTMotzkinCount t n
          (h - binomialTMotzkinHeight t s) := by
  unfold binomialTMotzkinCount
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr <| ((Fin.snocEquiv fun _ => binomialTMotzkinStep t).subtypeEquiv
    fun y => (snoc_pred_iff t n h hh y.2 y.1).symm).symm.trans
      (Equiv.subtypeProdEquivSigmaSubtype _)

private theorem binomialTMotzkinStep_sum (t : ℕ) (f : ℤ → ℕ) :
    ∑ s : binomialTMotzkinStep t, f (binomialTMotzkinHeight t s)
      = ∑ k ∈ Finset.range (t + 1), Nat.choose t k * f (1 - (k : ℤ)) := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range fun k => Nat.choose t k * f (1 - (k : ℤ))]
  simp [binomialTMotzkinHeight]

private noncomputable def binomialTMotzkinDeficitPoly (t N : ℕ) : Polynomial ℚ :=
  (1 + Polynomial.X) ^ (t * N) - Polynomial.C (t : ℚ) * Polynomial.X * (1 + Polynomial.X) ^
      (t * N - 1)

private theorem binomialTMotzkinDeficitPoly_succ (t N : ℕ) (ht : 1 ≤ t) (hN : 1 ≤ N) :
    binomialTMotzkinDeficitPoly t (N + 1)
      = (1 + Polynomial.X) ^ t * binomialTMotzkinDeficitPoly t N := by
  unfold binomialTMotzkinDeficitPoly
  have hpos : 1 ≤ t * N := by
    calc 1 = 1 * 1 := by ring
    _ ≤ t * N := Nat.mul_le_mul ht hN
  have h1 : t * (N + 1) = t * N + t := by ring
  have h2 : t * (N + 1) - 1 = t + (t * N - 1) := by omega
  rw [h2, h1, pow_add]
  ring

private theorem binomialTMotzkinDeficitPoly_coeff_zero (t N : ℕ) :
    (binomialTMotzkinDeficitPoly t N).coeff 0 = 1 := by
  unfold binomialTMotzkinDeficitPoly
  rw [Polynomial.coeff_sub]
  have hX : (Polynomial.C (t : ℚ) * Polynomial.X * (1 + Polynomial.X) ^ (t * N - 1)).coeff 0 =
      0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    simp
  rw [hX, sub_zero]
  rw [Polynomial.coeff_one_add_X_pow]
  simp

private theorem binomialTMotzkinDeficitPoly_coeff_succ (t N r : ℕ) :
    (binomialTMotzkinDeficitPoly t N).coeff (r + 1)
      = (Nat.choose (t * N) (r + 1) : ℚ) - (t : ℚ) * (Nat.choose (t * N - 1) r : ℚ) := by
  unfold binomialTMotzkinDeficitPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow]
  congr 1
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_one_add_X_pow]

private theorem powerSeries_coeff_mul_congr_of_coeff_eq {R : Type*} [CommSemiring R]
    (U V W : PowerSeries R) (N : ℕ) (h : ∀ m ≤ N, U.coeff m = V.coeff m) :
    (W * U).coeff N = (W * V).coeff N := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hj : p.2 ≤ N := by omega
  rw [h p.2 hj]

private theorem binomialTMotzkin_pow_coeff_shift_a (Q : PowerSeries ℚ) (t n : ℕ) :
    ((1 + PowerSeries.X * Q) ^ t).coeff (n + 1)
      = ∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℚ) * (PowerSeries.X ^ k * Q ^ (k + 1)).coeff
          n := by
  have hcomm : (1 + PowerSeries.X * Q : PowerSeries ℚ) = PowerSeries.X * Q + 1 := by ring
  rw [hcomm, add_pow, map_sum, Finset.sum_range_succ']
  have hzero : ((PowerSeries.X * Q) ^ 0 * 1 ^ (t - 0) * Nat.cast (Nat.choose t 0)).coeff (n + 1) =
      0 := by
    simp
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have heq : (PowerSeries.X * Q : PowerSeries ℚ) ^ (k + 1) * 1 ^ (t - (k + 1)) * Nat.cast
      (Nat.choose t (k + 1))
      = Nat.cast (Nat.choose t (k + 1)) * (PowerSeries.X * (PowerSeries.X ^ k * Q ^ (k + 1))) := by
    ring
  rw [heq, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_succ_X_mul]

private theorem binomialTMotzkin_pow_coeff_shift_b (Q : PowerSeries ℚ) (t n h : ℕ) (hh : 1 ≤ h) :
    (PowerSeries.X ^ h * Q ^ h * (1 + PowerSeries.X * Q) ^ t).coeff (n + 1)
      = ∑ k ∈ Finset.range (t + 1), (Nat.choose t k : ℚ) *
          (PowerSeries.X ^ (h - 1 + k) * Q ^ (h + k)).coeff n := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcomm : (1 + PowerSeries.X * Q : PowerSeries ℚ) = PowerSeries.X * Q + 1 := by ring
  rw [hcomm, add_pow, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have heq : (PowerSeries.X : PowerSeries ℚ) ^ (h' + 1) * Q ^ (h' + 1) *
      ((PowerSeries.X * Q) ^ k * 1 ^ (t - k) * Nat.cast (Nat.choose t k))
      = Nat.cast (Nat.choose t k) * (PowerSeries.X *
          (PowerSeries.X ^ (h' + k) * Q ^ (h' + 1 + k))) := by
    ring
  rw [heq, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_succ_X_mul]

private theorem binomialTMotzkinCount_succ_height (t n h : ℕ) :
    binomialTMotzkinCount t (n + 1) h
      = ∑ k ∈ Finset.range (t + 1),
        Nat.choose t k * binomialTMotzkinCount t n ((h : ℤ) + (k : ℤ) - 1) := by
  rw [binomialTMotzkinCount_succ t n _ (Nat.cast_nonneg _),
    binomialTMotzkinStep_sum t fun x => binomialTMotzkinCount t n ((h : ℤ) - x)]
  simp only [sub_sub_eq_add_sub]

private theorem binomialTMotzkinCount_succ_zero (t n : ℕ) :
    binomialTMotzkinCount t (n + 1) 0
      = ∑ k ∈ Finset.range t,
        Nat.choose t (k + 1) * binomialTMotzkinCount t n k := by
  have hmain := binomialTMotzkinCount_succ_height t n 0
  rw [Finset.sum_range_succ', binomialTMotzkinCount_of_neg t n _ (by simp), mul_zero,
    add_zero] at hmain
  simpa [← add_assoc] using hmain

private theorem binomialTMotzkinCount_succ_deficit (t n r : ℕ) (hr : r ≤ n + 1) :
    binomialTMotzkinCount t (n + 1) ((((n + 1 : ℕ)) : ℤ) - (((r : ℕ)) : ℤ))
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        Nat.choose t ij.1 * binomialTMotzkinCount t n ((((n : ℕ)) : ℤ) - (((ij.2 : ℕ)) : ℤ)) := by
  rw [← Int.natCast_sub hr, binomialTMotzkinCount_succ_height,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.eventually_constant_sum (N := t + 1) (n := t + 1 + r)
      (fun k hk => by rw [Nat.choose_eq_zero_of_lt hk, zero_mul]) (by omega),
    Finset.eventually_constant_sum (N := r + 1)
      (fun k hk => by rw [binomialTMotzkinCount_of_gt t n _ (by omega), mul_zero]) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr := Finset.mem_range.mp hk
  congr 2
  omega

/-- The absorption identity `a * C(a - 1, k) = C(a, k + 1) * (k + 1)` for `0 < a`, cast to `ℚ`. -/
private theorem cast_mul_choose_pred (a k : ℕ) (ha : 0 < a) :
    (a : ℚ) * (Nat.choose (a - 1) k : ℚ) = (Nat.choose a (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
  have key := Nat.add_one_mul_choose_eq (a - 1) k
  rw [Nat.sub_add_cancel ha] at key
  exact_mod_cast key

private theorem binomialTMotzkinDeficitPoly_coeff_top (t N : ℕ) (ht : 1 ≤ t) (hN : 1 ≤ N) :
    (binomialTMotzkinDeficitPoly t N).coeff N = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have habs := cast_mul_choose_pred (t * (m + 1)) m (Nat.mul_pos ht hN)
  rw [binomialTMotzkinDeficitPoly_coeff_succ, sub_eq_zero]
  push_cast at habs
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero (R := ℚ) m) ?_
  linear_combination -habs

private theorem binomialTMotzkinDeficitPoly_coeff_pred (t n : ℕ) (ht : 1 ≤ t) :
    (binomialTMotzkinDeficitPoly t (n + 1)).coeff n
      = ((((Nat.choose (t * (n + 1)) (n + 1) : ℕ))) : ℚ)
        / (((((t - 1) * (n + 1) + 1 : ℕ))) : ℚ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  cases n with
  | zero => simp [binomialTMotzkinDeficitPoly_coeff_zero]
  | succ m =>
    have habs := cast_mul_choose_pred ((s + 1) * (m + 1 + 1)) m (by positivity)
    have hsucc := congrArg (Nat.cast (R := ℚ))
      (Nat.choose_succ_right_eq ((s + 1) * (m + 1 + 1)) (m + 1))
    rw [show (s + 1) * (m + 1 + 1) - (m + 1) = s * (m + 1 + 1) + 1 by
      rw [Nat.succ_mul]; omega] at hsucc
    rw [binomialTMotzkinDeficitPoly_coeff_succ]
    push_cast at habs hsucc ⊢
    refine mul_right_cancel₀ (b := (m : ℚ) + 1 + 1) (by positivity) ?_
    linear_combination -((s : ℚ) * (m + 1 + 1) + 1) * habs - hsucc

private theorem binomialTMotzkinCount_eq_deficitPoly_coeff (t n : ℕ) (ht : 1 ≤ t) :
    ∀ r : ℕ, r ≤ n + 1 →
      ((((binomialTMotzkinCount t n ((((n : ℕ)) : ℤ) - ((((r : ℕ))) : ℤ)) : ℕ))) : ℚ)
      = (binomialTMotzkinDeficitPoly t (n + 1)).coeff r := by
  induction n with
  | zero =>
    intro r hr
    interval_cases r
    · simp [binomialTMotzkinCount_zero, binomialTMotzkinDeficitPoly_coeff_zero]
    · rw [binomialTMotzkinDeficitPoly_coeff_top t _ ht le_rfl,
        binomialTMotzkinCount_of_neg t 0 _ (by simp), Nat.cast_zero]
  | succ n ih =>
    intro r hr
    by_cases hr' : r ≤ n + 1
    · rw [binomialTMotzkinCount_succ_deficit t n r hr', Nat.cast_sum,
        binomialTMotzkinDeficitPoly_succ t (n + 1) ht (by omega), Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [Nat.cast_mul, ih ij.2 (by omega), Polynomial.coeff_one_add_X_pow]
    · obtain rfl : r = n + 1 + 1 := by omega
      rw [binomialTMotzkinDeficitPoly_coeff_top t _ ht (by omega),
        binomialTMotzkinCount_of_neg t (n + 1) _ (by omega), Nat.cast_zero]

private noncomputable abbrev binomialTMotzkinPS (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((((binomialTMotzkinCount t n 0 : ℕ))) : ℚ))

private theorem binomialTMotzkinPS_coeff (t n : ℕ) :
    (binomialTMotzkinPS t).coeff n = ((((binomialTMotzkinCount t n 0 : ℕ))) : ℚ) := by
  unfold binomialTMotzkinPS
  rw [PowerSeries.coeff_mk]

private theorem binomialTMotzkin_catalanGF_eq (t : ℕ) (ht : 1 ≤ t) :
    PowerSeries.mk (fun n => ((((Nat.choose (t * n) n : ℕ))) : ℚ) / (((((t - 1) * n + 1 : ℕ))) : ℚ))
      = 1 + PowerSeries.X * binomialTMotzkinPS t := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hcount := binomialTMotzkinCount_eq_deficitPoly_coeff t n ht n (Nat.le_succ n)
    rw [sub_self, binomialTMotzkinDeficitPoly_coeff_pred t n ht] at hcount
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, hcount]

private theorem binomialTMotzkin_fixedPoint (t : ℕ) :
    binomialTMotzkinPS t = (1 + PowerSeries.X * binomialTMotzkinPS t) ^ t := by
  have key : ∀ n : ℕ,
      (∀ m, m ≤ n → (binomialTMotzkinPS t).coeff m
        = ((1 + PowerSeries.X * binomialTMotzkinPS t) ^ t).coeff m)
      ∧ (∀ h : ℕ, ((((binomialTMotzkinCount t n ((((h : ℕ))) : ℤ) : ℕ))) : ℚ)
        = (PowerSeries.X ^ h * binomialTMotzkinPS t ^ (h + 1)).coeff n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun m hm => ?_, fun h => ?_⟩
      · obtain rfl := Nat.le_zero.mp hm
        simp [binomialTMotzkinCount_zero]
      · cases h with
        | zero => simp
        | succ m =>
          simp [binomialTMotzkinCount_zero, PowerSeries.coeff_X_pow_mul', Nat.cast_add_one_ne_zero]
    | succ n ih =>
      have ihC : ∀ m, m ≤ n + 1 → (binomialTMotzkinPS t).coeff m
          = ((1 + PowerSeries.X * binomialTMotzkinPS t) ^ t).coeff m := by
        intro m hm
        obtain hm | rfl := Nat.le_succ_iff.mp hm
        · exact ih.1 m hm
        · rw [binomialTMotzkinPS_coeff, binomialTMotzkinCount_succ_zero,
            binomialTMotzkin_pow_coeff_shift_a, Nat.cast_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul, ih.2 k]
      refine ⟨ihC, fun h => ?_⟩
      cases h with
      | zero => simp
      | succ m =>
        rw [pow_succ _ (m + 1), ← mul_assoc,
          powerSeries_coeff_mul_congr_of_coeff_eq _ _ _ (n + 1) ihC,
          binomialTMotzkin_pow_coeff_shift_b _ t n (m + 1) (by omega),
          binomialTMotzkinCount_succ_height, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, show ((m + 1 : ℕ) : ℤ) + k - 1 = (m + k : ℕ) by omega, ih.2,
          Nat.add_sub_cancel, Nat.add_right_comm]
  exact PowerSeries.ext fun n => (key n).1 n le_rfl

/--
**Generating function of binomial Motzkin paths.** Let $t \ge 1$. A binomial $[t]$-Motzkin step
is one of $\binom{t}{k}$ differently colored steps that change the height by $1 - k$, for some
$k \in \{0, 1, \dots, t\}$. For $n \ge 0$ let $M_n$ be the number of sequences of $n$ such steps
for which, starting from height $0$, the height after the first $m$ steps is nonnegative for
every $0 \le m \le n$ and the height after all $n$ steps is $0$. Then, as formal power series
over $\mathbb{Q}$,

$$\sum_{n \ge 0} M_n z^n = C_t(z)^t, \qquad
C_t(z) = \sum_{n \ge 0} \frac{1}{(t-1)n + 1} \binom{tn}{n} z^n.$$

Proves `Wanted` entry `binomial_tMotzkin_generatingFunction`.

Source: Naiomi T. Cameron and Jillian E. McLeod, "Returns and Hills on
Generalized Dyck Paths," Journal of Integer Sequences 19 (2016), Article
16.6.1, Theorem (binomial `[t]`-Motzkin generating function), lines 987–989,
https://cs.uwaterloo.ca/journals/JIS/VOL19/McLeod/mcleod3.tex
-/
theorem binomial_tMotzkin_generatingFunction
    (t : ℕ) (ht : 1 ≤ t) :
    let Step := Σ k : Fin (t + 1), Fin (Nat.choose t k)
    let heightChange : Step → ℤ := fun s => 1 - (s.1 : ℤ)
    let pathCount : ℕ → ℕ := fun n =>
      Fintype.card {p : Fin n → Step //
        (∀ m : Fin (n + 1),
          0 ≤ ∑ i : Fin n, if i.1 < m.1 then heightChange (p i) else 0) ∧
        ∑ i : Fin n, heightChange (p i) = 0}
    let catalanGF : PowerSeries ℚ := PowerSeries.mk fun n =>
      (Nat.choose (t * n) n : ℚ) / (((t - 1) * n + 1 : ℕ) : ℚ)
    PowerSeries.mk (fun n => (pathCount n : ℚ)) = catalanGF ^ t := by
  intro Step heightChange pathCount catalanGF
  have hPS : PowerSeries.mk (fun n => (((pathCount n : ℕ)) : ℚ))
      = binomialTMotzkinPS t := rfl
  have hCG : catalanGF
      = PowerSeries.mk (fun n => ((((Nat.choose (t * n) n : ℕ))) : ℚ)
        / (((((t - 1) * n + 1 : ℕ))) : ℚ)) := rfl
  rw [hPS, hCG, binomialTMotzkin_catalanGF_eq t ht]
  exact binomialTMotzkin_fixedPoint t

end MetaMathlibExt
end
