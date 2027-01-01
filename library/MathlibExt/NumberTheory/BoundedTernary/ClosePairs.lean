/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.RootBand
public import Mathlib.Data.Nat.Log
import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumTotient
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting nearby roots

Partition by signed trace offset and by a dyadic scale for the root distance.
At a fixed scale the orbit bound costs a gcd, whose sum over offsets is controlled
by the incomplete gcd sum identity.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.RootDatum

open Finset

private lemma dyadic {C u v : ℝ} (hc : 0 < C) (hu : 1 ≤ C * u) (hv : 1 ≤ C * v)
    (he : Nat.log 2 ⌊C * u⌋₊ = Nat.log 2 ⌊C * v⌋₊) : u ≤ 2 * v := by
  have h₁ : 1 ≤ ⌊C * v⌋₊ := Nat.le_floor (by simpa using hv)
  have h₂ := Nat.pow_log_le_self 2 (show ⌊C * v⌋₊ ≠ 0 by omega)
  have h₃ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊C * u⌋₊
  rw [he, pow_succ'] at h₃
  have h₄ := (Nat.floor_lt (by linarith : 0 ≤ C * u)).mp
    (h₃.trans_le (Nat.mul_le_mul_left 2 h₂))
  push_cast at h₄
  apply le_of_mul_le_mul_left _ hc
  linarith [Nat.floor_le (by linarith : 0 ≤ C * v)]

private lemma gcd_sum {n : ℕ} (hn : 0 < n) (D : ℕ) :
    ∑ i ∈ Icc 1 D, i.gcd n ≤ n.divisors.card * D := by
  rw [MetaMathlibExt.sum_gcd_Icc_eq_totient_floor D n hn.ne']
  simpa using sum_le_sum (s := n.divisors) fun i _ =>
    (Nat.mul_le_mul_right (D / i) (Nat.totient_le i)).trans (Nat.mul_div_le D i)

private lemma discriminant {n : ℕ} {k : ℤ}
    (hp : 0 < (k - 2 * (n : ℤ)).natAbs) (hl : (k - 2 * (n : ℤ)).natAbs < 4 * n) :
    k ^ 2 ≠ 4 * (n : ℤ) ^ 2 ∧ (4 * (n : ℤ) ^ 2 - k ^ 2).natAbs ≤ 40 * n ^ 2 := by
  have hu : k ^ 2 ≤ 36 * (n : ℤ) ^ 2 := by
    nlinarith [show -(6 * (n : ℤ)) ≤ k by omega, show k ≤ 6 * (n : ℤ) by omega]
  constructor
  · rw [show 4 * (n : ℤ) ^ 2 = (2 * n : ℤ) ^ 2 by ring, Ne, sq_eq_sq_iff_eq_or_eq_neg]
    omega
  · rw [← Int.ofNat_le, Int.natCast_natAbs]
    push_cast
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg k]

variable {n : ℕ} {ι : Type*} {t R : ℝ} {D T : ℕ}

private lemma fixed_offset (s : Finset ι) (x y : ι → RootDatum n)
    (hinj : Set.InjOn (fun i => (x i, y i)) s)
    (ht : t ^ 2 = n) (hr : 1 ≤ R) (hn : 0 < n) (hd : D < 4 * n)
    (hT : ∀ d : ℕ, d ≤ 40 * n ^ 2 → d.divisors.card ≤ T)
    (hs : ∀ i ∈ s, (x i).Separated (y i) t (2 * R))
    {C : ℝ} (hc : 0 < C)
    (hw : ∀ i ∈ s, (x i).pairing (y i) - 2 * (n : ℤ) ≠ 0 ∧
      1 ≤ C * |(x i).root t - (y i).root t| ∧ C * |(x i).root t - (y i).root t| ≤ D)
    (k : ℤ) (hk : (k - 2 * (n : ℤ)).natAbs ≤ D)
    (he : ∀ i ∈ s, (x i).pairing (y i) = k) :
    s.card ≤ 2 * T ^ 2 * Int.gcd (2 * (n : ℤ)) (k - 2 * n) *
      (2 * ⌊(2 * R) ^ 11⌋₊ + 1) ^ 4 * (Nat.log 2 D + 1) := by
  classical
  obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp
  have h := (hw i hi).1
  rw [he i hi] at h
  obtain ⟨hk₂, hΔ⟩ := discriminant (Int.natAbs_pos.mpr h) (hk.trans_lt hd)
  let bin (j : ι) := Nat.log 2 ⌊C * |(x j).root t - (y j).root t|⌋₊
  have hm (j) (hj : j ∈ s) : bin j ∈ range (Nat.log 2 D + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.floor_le_of_le (hw j hj).2.2)))
  refine (card_le_mul_card_image_of_maps_to hm
    (2 * T ^ 2 * Int.gcd (2 * (n : ℤ)) (k - 2 * n) *
      (2 * ⌊(2 * R) ^ 11⌋₊ + 1) ^ 4) ?_).trans (by rw [card_range])
  intro b _
  let S := {j ∈ s | bin j = b}
  have key (j : ↥S) : j.val ∈ s ∧ bin j.val = b := mem_filter.mp j.property
  have hl := card_at_pairing (fun j : ↥S => x j) (fun j : ↥S => y j)
    (fun j l h => Subtype.ext (hinj (key j).1 (key l).1 h)) ht (by linarith : 2 ≤ 2 * R)
    hn hk₂ (fun j => he _ (key j).1) (fun j => hs _ (key j).1)
    (fun j l => dyadic hc (hw _ (key j).1).2.1 (hw _ (key l).1).2.1
      ((key j).2.trans (key l).2.symm))
  rw [Fintype.card_coe] at hl
  exact hl.trans (by have := hT _ hΔ; gcongr)

/-- Let `t` be the positive irrational square root of a positive natural number `n`.
Take an injectively indexed finite family of pairs of distinct moduli in the band
at `t` and `R ≥ 1`. Suppose each distance between roots at `t` is at most `ρ`, with
`Rρ ≤ 1` and `4nR³ρ ≤ D < 4n`. If `T` bounds the divisor count up to `40n²`, the family
has size at most `4T²(2⌊(2R)¹¹⌋ + 1)⁴(1 + ⌊log₂ D⌋)τ(2n)D` (taking log zero as zero). -/
public theorem card_close_pairs (s : Finset ι) (x y : ι → RootDatum n)
    (hinj : Set.InjOn (fun i => (x i, y i)) s)
    (ht : 0 < t) (ht₂ : t ^ 2 = n) (hi : Irrational t) (hr : 1 ≤ R) (hn : 0 < n)
    {ρ : ℝ} (hρ : R * ρ ≤ 1) (hc : 4 * n * R ^ 3 * ρ ≤ D) (hd : D < 4 * n)
    (hT : ∀ d : ℕ, d ≤ 40 * n ^ 2 → d.divisors.card ≤ T)
    (hs : ∀ i ∈ s, (x i).InBand t R ∧ (y i).InBand t R ∧
      (x i).a ≠ (y i).a ∧ |(x i).root t - (y i).root t| ≤ ρ) :
    s.card ≤ 4 * T ^ 2 * (2 * ⌊(2 * R) ^ 11⌋₊ + 1) ^ 4 *
      (Nat.log 2 D + 1) * (2 * n).divisors.card * D := by
  classical
  let C := 4 * (n : ℝ) * R ^ 3
  let δ (i : ι) := (x i).pairing (y i) - 2 * (n : ℤ)
  let f (i : ι) := (decide (0 ≤ δ i), (δ i).natAbs)
  let A := 2 * T ^ 2 * (2 * ⌊(2 * R) ^ 11⌋₊ + 1) ^ 4 * (Nat.log 2 D + 1)
  have hC : 0 < C := by unfold C; positivity
  have hw (i) (h : i ∈ s) :
      0 < (δ i).natAbs ∧ ((δ i).natAbs : ℝ) ≤ C * |(x i).root t - (y i).root t| ∧
      C * |(x i).root t - (y i).root t| ≤ D := by
    obtain ⟨hx, hy, ha, he⟩ := hs i h
    obtain ⟨hu, hv⟩ := hx.offset hy ht ht₂ hi hr ha
    exact ⟨hu, hv, (mul_le_mul_of_nonneg_left he hC.le).trans hc⟩
  have hm : Set.MapsTo f s (↑((univ : Finset Bool) ×ˢ Icc 1 D) : Set (Bool × ℕ)) := by
    intro i h
    obtain ⟨hu, hv, he⟩ := hw i h
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨hu,
      (Nat.cast_le (α := ℝ)).mp (hv.trans he)⟩⟩
  have hf (z : Bool × ℕ) (hz : z ∈ (univ : Finset Bool) ×ˢ Icc 1 D) :
      #{i ∈ s | f i = z} ≤ A * z.2.gcd (2 * n) := by
    let k : ℤ := 2 * (n : ℤ) + (if z.1 then (z.2 : ℤ) else -z.2)
    have hk : (k - 2 * (n : ℤ)).natAbs = z.2 := by simp [k, apply_ite Int.natAbs]
    have h := (mem_Icc.mp (mem_product.mp hz).2).2
    rw [← hk] at h
    have he (i) (hi : i ∈ s) : (x i).Separated (y i) t (2 * R) := by
      obtain ⟨hx, hy, ha, hd⟩ := hs i hi
      exact hx.separated hy ht (by assumption) hr ha
        ((mul_le_mul_of_nonneg_left hd (by linarith)).trans hρ)
    have h' := fixed_offset {i ∈ s | f i = z} x y (hinj.mono (filter_subset _ _)) ht₂ hr
      hn hd hT (fun i hi => he i (mem_filter.mp hi).1) hC
      (fun i hi => by
        obtain ⟨hu, hv, hw⟩ := hw i (mem_filter.mp hi).1
        exact ⟨Int.natAbs_pos.mp hu, le_trans (by exact_mod_cast hu) hv, hw⟩) k h
      (fun i hi => by
        have hz := (mem_filter.mp hi).2
        unfold k
        rw [← hz]
        simp only [f, decide_eq_true_eq]
        unfold δ
        split <;> omega)
    have hg : Int.gcd (2 * (n : ℤ)) (k - 2 * n) = z.2.gcd (2 * n) := by
      change (2 * (n : ℤ)).natAbs.gcd (k - 2 * (n : ℤ)).natAbs = _
      rw [hk, Nat.gcd_comm]
      rw [show (2 * (n : ℤ)).natAbs = 2 * n by omega]
    rw [hg] at h'
    exact h'.trans (by unfold A; exact le_of_eq (by ring))
  rw [card_eq_sum_card_fiberwise hm]
  refine (sum_le_sum hf).trans ?_
  rw [sum_product]
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
  refine (Nat.mul_le_mul_left A (Nat.mul_le_mul_left 2 (gcd_sum (by omega : 0 < 2 * n) D))).trans ?_
  unfold A
  exact le_of_eq (by ring)

end MathlibExt.NumberTheory.BoundedTernary.RootDatum
