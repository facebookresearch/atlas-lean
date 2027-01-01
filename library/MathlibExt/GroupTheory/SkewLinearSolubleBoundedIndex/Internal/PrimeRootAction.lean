/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct

/-!
# Cyclic actions with a full orbit on a root of unity of prime-power order

Let `L` be a field in the `l × l` matrices over a division ring, `l ≠ 0`, `p` a prime, and let a
matrix `v` act on `L` as the square of an automorphism `δ`. Let `v ^ p ^ t` be the image of an
element `ε` with `ε ^ p ^ k = 1`, and let `ξ ∈ L` have order `p ^ k` and be fixed by `(δ ^ 2) ^ i`
only when `p ^ t ∣ i`. Then `p ^ t ≤ l` (`p_action_le`).

If `t ≥ 1`, then `δ ^ 2` sends `ξ` to `ξ ^ b` with `b ≡ 1` modulo `p`, and modulo `4` when `p = 2`
because `b` is a square. Comparing the powers of `p` that divide `1 + b + ⋯ + b ^ (p ^ t - 1)` and
`b - 1` shows that `ε`, which `δ ^ 2` fixes, is the norm of a power of `ξ`. Then `split_bound`
applies.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

variable {p k t b : ℕ}

private theorem pow_multiplicity (hp : p.Prime) (hb : 1 < b) (hbp : p ∣ b - 1)
    (hfour : p = 2 → 4 ∣ b - 1) (t : ℕ) :
    multiplicity p (b ^ (p ^ t) - 1) = multiplicity p (b - 1) + t := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬p ∣ b := fun h => hp.ne_one (Nat.dvd_one.mp (by
    have h1 := Nat.dvd_sub h hbp
    rwa [Nat.sub_sub_self hb.le] at h1))
  by_cases h : p = 2
  · subst p
    obtain _ | t := t
    · simp
    have hm : multiplicity 2 (b + 1) = 1 := by
      have := hfour rfl
      apply multiplicity_eq_of_dvd_of_not_dvd
      · norm_num; omega
      · norm_num; omega
    have he := Nat.multiplicity_pow_two_sub_one hb hn (by positivity : (2 : ℕ) ^ (t+1) ≠ 0)
      (even_two.pow_of_ne_zero (Nat.succ_ne_zero t))
    rw [hm, multiplicity_pow_self_of_prime hp.prime] at he
    omega
  simpa only [one_pow, multiplicity_pow_self_of_prime hp.prime] using
    Nat.multiplicity_pow_sub_pow (hp.odd_of_ne_two h) hb hbp hn (pow_ne_zero t hp.ne_zero)

private theorem norm_multiplicity (hp : p.Prime) (hb : 1 < b) (hbp : p ∣ b - 1)
    (hfour : p = 2 → 4 ∣ b - 1) (t : ℕ) :
    multiplicity p (∑ i ∈ Finset.range (p ^ t), b ^ i) = t := by
  have : Fact p.Prime := ⟨hp⟩
  have he := pow_multiplicity hp hb hbp hfour t
  have hsum : (∑ i ∈ Finset.range (p ^ t), b ^ i) ≠ 0 := by
    exact (Finset.sum_pos (fun i _ => pow_pos (by omega : 0 < b) i)
      ⟨0, Finset.mem_range.mpr (pow_pos hp.pos _)⟩).ne'
  rw [← geom_sum_mul_of_one_le hb.le, Nat.multiplicity_mul hsum (by omega)] at he
  omega

private theorem order_bound_norm (hp : p.Prime) (hb : 1 < b) (hbp : p ∣ b - 1)
    (hfour : p = 2 → 4 ∣ b - 1) (hm : ¬p ^ k ∣ b ^ (p ^ t) - 1)
    {d : ℕ} (hd : d ∣ p ^ k) (hdb : d ∣ b - 1) :
    d ∣ p ^ k / Nat.gcd (p ^ k) (∑ i ∈ Finset.range (p ^ (t+1)), b ^ i) := by
  let : Fact p.Prime := ⟨hp⟩
  have hgt : 1 < b ^ (p ^ t) := one_lt_pow₀ hb (pow_ne_zero _ hp.ne_zero)
  rw [multiplicity_dvd_iff_le (by omega), pow_multiplicity hp hb hbp hfour] at hm
  let a := ∑ i ∈ Finset.range (p ^ (t+1)), b ^ i
  have hn : a ≠ 0 := (Finset.sum_pos (fun i _ => pow_pos (by omega : 0 < b) i)
    ⟨0, Finset.mem_range.mpr (pow_pos hp.pos _)⟩).ne'
  rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) a)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hle := Nat.gcd_dvd_right (p ^ k) a
  rw [he, multiplicity_dvd_iff_le hn] at hle
  have hva : multiplicity p a = t + 1 := norm_multiplicity hp hb hbp hfour _
  rw [multiplicity_dvd_iff_le (by omega)] at hdb
  change Nat.gcd (p ^ k) a * p ^ j ∣ p ^ k
  rw [he, ← pow_add]
  exact pow_dvd_pow _ (by omega)

variable {L E : Type} [Field L] [DivisionRing E] {l : ℕ}

private theorem norm_exists (hp : p.Prime) (δ : L ≃+* L) (ξ ε : L)
    (hξ : orderOf ξ = p ^ k) (hε : ε ^ (p ^ k) = 1)
    (hfix : (δ ^ 2) ε = ε) (hfaith : ∀ i : ℕ, ((δ ^ 2) ^ i) ξ = ξ → p ^ t ∣ i)
    (hper : ((δ ^ 2) ^ (p ^ t)) ξ = ξ) :
    ∃ x : L, ∏ i ∈ Finset.range (p ^ t), ((δ ^ 2) ^ i) x = ε := by
  have : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  cases t with
  | zero => exact ⟨ε, by simp⟩
  | succ t =>
    have hprim : IsPrimitiveRoot ξ (p ^ k) := hξ ▸ IsPrimitiveRoot.orderOf ξ
    have hm : ((δ ^ 2) ^ (p ^ t)) ξ ≠ ξ := by
      intro h
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hfaith _ h)
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self t)).not_ge hle
    have hk : 0 < k := by
      by_contra! h
      have h1 := orderOf_eq_one_iff.mp (hξ.trans (by rw [show k = 0 by omega, pow_zero]))
      exact hm (by rw [h1, map_one])
    obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one (ξ := δ ξ)
      (by rw [← map_pow, hprim.pow_eq_one, map_one])
    let b := a ^ 2
    have hδ : (δ ^ 2) ξ = ξ ^ b := by
      rw [sq, RingAut.mul_apply, ← ha, map_pow, ← ha, ← pow_mul, ← sq]
    have hit (i : ℕ) : ((δ ^ 2) ^ i) ξ = ξ ^ (b ^ i) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, map_pow, hδ, ← pow_mul, pow_succ']
    have hb : 1 < b := by
      by_contra! h
      rcases (show b = 0 ∨ b = 1 by omega) with h | h
      · have h1 : ξ = 1 := (δ ^ 2).injective (by rw [hδ, h, pow_zero, map_one])
        exact hm (by rw [h1, map_one])
      exact hm (by rw [hit, h, one_pow, pow_one])
    have hbe : p ∣ b - 1 := by
      rw [hit] at hper
      have hd := hprim.dvd_of_pow_eq_one (b ^ p ^ (t+1) - 1) (by
        rw [pow_sub₀ ξ (hprim.ne_zero (NeZero.ne _)) (one_le_pow₀ hb.le), hper, pow_one,
          mul_inv_cancel₀ (hprim.ne_zero (NeZero.ne _))])
      have hmod := (Nat.modEq_iff_dvd' (one_le_pow₀ hb.le)).mpr
        ((dvd_pow_self p hk.ne').trans hd)
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card_pow] at hmod
      exact (Nat.modEq_iff_dvd' hb.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod)
    have hfour : p = 2 → 4 ∣ b - 1 := by
      rintro rfl
      have hodd : Odd a := by
        by_contra hn
        have hh : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
        have hh' : 2 ∣ b := hh.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
        omega
      exact dvd_trans (by decide : 4 ∣ 8) (Nat.eight_dvd_sq_sub_one_of_odd hodd)
    have hmiss : ¬p ^ k ∣ b ^ (p ^ t) - 1 := by
      intro h
      apply hm
      rw [hit, ← pow_sub_one_mul (pow_ne_zero (p ^ t) (by omega : b ≠ 0)) ξ,
        (hprim.pow_eq_one_iff_dvd _).mpr h, one_mul]
    obtain ⟨e, _, he⟩ := hprim.eq_pow_of_pow_eq_one hε
    have hefix : ε ^ b = ε := by
      rw [← he] at hfix ⊢
      rw [map_pow, hδ, pow_right_comm] at hfix
      exact hfix
    have he0 : ε ≠ 0 := fun hx => one_ne_zero (hε.symm.trans
      (by rw [hx, zero_pow (NeZero.ne _)]))
    have hed : orderOf ε ∣ b - 1 := orderOf_dvd_of_pow_eq_one (by
      rw [pow_sub₀ ε he0 hb.le, hefix, pow_one, mul_inv_cancel₀ he0])
    have hdiv := order_bound_norm hp hb hbe hfour hmiss (orderOf_dvd_of_pow_eq_one hε) hed
    let S := ∑ i ∈ Finset.range (p ^ (t+1)), b ^ i
    have hs0 : S ≠ 0 := (Finset.sum_pos (fun i _ => pow_pos (by omega : 0 < b) i)
      ⟨0, Finset.mem_range.mpr (pow_pos hp.pos _)⟩).ne'
    have hd : orderOf ε ∣ orderOf (ξ ^ S) := by rw [orderOf_pow' _ hs0, hξ]; exact hdiv
    let : NeZero (orderOf (ξ ^ S)) := ⟨by
      rw [orderOf_pow' _ hs0, hξ]
      exact (Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))).ne'⟩
    obtain ⟨j, _, hj⟩ := (IsPrimitiveRoot.orderOf (ξ ^ S)).eq_pow_of_pow_eq_one
      (orderOf_dvd_iff_pow_eq_one.mp hd)
    refine ⟨ξ ^ j, ?_⟩
    simp only [map_pow, hit]
    rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
    exact hj

-- If `δ ^ 2` has a full orbit on a root of unity of order `p ^ k`, its order is at most the matrix
-- size.
public theorem p_action_le [NeZero l] (hp : p.Prime) (ι : L →+* Matrix (Fin l) (Fin l) E)
    (δ : L ≃+* L) (ξ ε : L) (v : Matrix (Fin l) (Fin l) E)
    (hξ : orderOf ξ = p ^ k) (hε : ε ^ (p ^ k) = 1)
    (hfaith : ∀ i : ℕ, ((δ ^ 2) ^ i) ξ = ξ → p ^ t ∣ i)
    (hv : v ^ (p ^ t) = ι ε) (hc : ∀ a, v * ι a = ι ((δ ^ 2) a) * v) : p ^ t ≤ l := by
  let : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he0 : ε ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at hε
    exact zero_ne_one hε
  have hu : IsUnit (v ^ p ^ t) := hv.symm ▸ (isUnit_iff_ne_zero.mpr he0).map ι
  have hvu := (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).mp hu
  have hfix : (δ ^ 2) ε = ε := by
    apply ι.injective
    apply hvu.mul_left_inj.mp
    rw [← hc, ← hv]
    exact (Commute.self_pow _ _).eq
  have hper : (δ ^ 2) ^ p ^ t = 1 := by
    apply RingEquiv.ext
    intro x
    apply ι.injective
    apply hu.mul_left_inj.mp
    change ι (((δ ^ 2) ^ (p ^ t)) x) * v ^ p ^ t = ι x * v ^ p ^ t
    rw [← pow_mul_eq ι (δ ^ 2) v hc, hv, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨x, hx⟩ := norm_exists hp δ ξ ε hξ hε hfix hfaith (by rw [hper]; rfl)
  exact split_bound ι (δ ^ 2) ξ ε x v hc hv hper hfaith he0 hx

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
