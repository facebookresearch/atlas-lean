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
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.RootNorm
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.SquareExtension

/-!
# Cyclic actions with a full orbit on roots of unity of prime order

Let `L` be a field of characteristic zero in the `l × l` matrices over a division ring, `l ≠ 0`. Let
a unit `u` act on `L` as an automorphism `σ` with `σ ^ p ^ t = 1`, where `p` is a prime, and let
`u ^ p ^ t` be the image of an element `ε` of order `p ^ s`. If some element of `L` of prime order
is fixed by `σ ^ i` only when `p ^ t ∣ i`, then `p ^ t ≤ 8 * l * p ^ s` (`cyclic_factor_bound`).

This is clear when `t ≤ s`. If `t > s` and `s = 0`, then `ε = 1` is the norm of `1` for `σ`. For
`t > s ≥ 1` and odd `p`, `ε` is a norm for `σ ^ p ^ s` by `exists_norm_eq_root`, and `split_bound`
gives `p ^ (t - s) ≤ l`. For `t > s ≥ 1` and `p = 2`, `exists_square_extension` provides a square
root of `ε` fixed by the extension of `σ ^ 2 ^ (s + 1)`, in matrices of size at most `2 * l`.
-/

noncomputable section

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

-- If `σ` has a full orbit on a root of unity of prime order, then `p ^ t ≤ 8 * l * p ^ s`.
public theorem cyclic_factor_bound {L E : Type} [Field L] [CharZero L] [DivisionRing E]
    {l p t s q : ℕ} [NeZero l] (hp : p.Prime) (hq : q.Prime)
    (ι : L →+* Matrix (Fin l) (Fin l) E) (u : (Matrix (Fin l) (Fin l) E)ˣ) (σ : L ≃+* L)
    (ξ ε : L) (hu : ∀ x, u.val * ι x = ι (σ x) * u.val) (hε : u.val ^ p ^ t = ι ε)
    (hord : orderOf ε = p ^ s) (hξ : orderOf ξ = q) (hσ : σ ^ p ^ t = 1)
    (hfaith : ∀ i : ℕ, (σ ^ i) ξ = ξ → p ^ t ∣ i) : p ^ t ≤ 8 * l * p ^ s := by
  have hl : 0 < l := NeZero.pos l
  rcases le_or_gt t s with hts | hts
  · exact (Nat.pow_le_pow_right hp.pos hts).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hι : Function.Injective ι := ι.injective
  have hε0 : ε ≠ 0 := fun h => by
    have h1 := pow_orderOf_eq_one ε
    rw [hord, h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
    exact zero_ne_one h1
  have hfix : σ ε = ε := by
    apply hι
    have h2 : u.val * ι ε = ι ε * u.val := by rw [← hε]; exact (Commute.self_pow _ _).eq
    exact (Units.mul_left_inj u).mp ((hu ε).symm.trans h2)
  have hqt : p ^ t ∣ q - 1 :=
    dvd_sub_one_of_faithful σ ξ hq hξ hfaith
  -- the reduction for `σ' = σ ^ p ^ j`, `j ≤ t`
  have hred (j : ℕ) (hj : j ≤ t) (x : L)
      (hxn : (∏ i ∈ Finset.range (p ^ (t - j)), ((σ ^ p ^ j) ^ i) x) = ε) :
      p ^ (t - j) ≤ l := by
    have hpt : p ^ t = p ^ j * p ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    have : NeZero (p ^ (t - j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine split_bound ι (σ ^ p ^ j) ξ ε x (u.val ^ p ^ j) (pow_mul_eq ι σ u.val hu _)
      (by rw [← pow_mul, ← hpt, hε]) (by rw [← pow_mul, ← hpt, hσ]) (fun i hi => ?_) hε0 hxn
    rw [← pow_mul] at hi
    have h := hfaith _ hi
    rw [hpt] at h
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos j) h
  have hfin (j : ℕ) (hj : j ≤ t) (h : p ^ (t - j) ≤ l) (hjs : j ≤ s + 1)
      (h2 : p ≠ 2 → j ≤ s) : p ^ t ≤ 8 * l * p ^ s := by
    have hpt : p ^ t = p ^ j * p ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    have hpj : p ^ j ≤ 2 * p ^ s := by
      by_cases hp2 : p = 2
      · subst hp2
        calc 2 ^ j ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hjs
          _ = 2 * 2 ^ s := by ring
      · exact (Nat.pow_le_pow_right hp.pos (h2 hp2)).trans (by omega)
    calc p ^ t = p ^ j * p ^ (t - j) := hpt
      _ ≤ (2 * p ^ s) * l := Nat.mul_le_mul hpj h
      _ ≤ 8 * l * p ^ s := by nlinarith [pow_pos hp.pos s]
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · have he1 : ε = 1 := orderOf_eq_one_iff.mp (by rw [hord, hs0, pow_zero])
    refine hfin s hts.le (hred s hts.le 1 ?_) (by omega) (fun _ => le_rfl)
    rw [he1]
    exact Finset.prod_eq_one fun i _ => map_one _
  have hfixk (k : ℕ) : (σ ^ k) ε = ε := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', RingAut.mul_apply, ih, hfix]
  by_cases hp2 : p = 2
  · subst hp2
    have hst : s + 1 ≤ t := hts
    have hpt : 2 ^ t = 2 ^ (s + 1) * 2 ^ (t - (s + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hst]
    have hδ2 : (σ ^ 2 ^ s) ^ 2 = σ ^ 2 ^ (s + 1) := by rw [← pow_mul, ← pow_succ]
    obtain ⟨F, _, _, j, _, hj, ρ, τ, y, z, w, hz, hy, hτz, hτn, hτf, hwn, hwc⟩ :=
      exists_square_extension (n := 2 ^ (t - (s + 1))) ι (σ ^ 2 ^ s) ξ ε (u.val ^ 2 ^ (s + 1))
        hs0 hord hξ (hfixk _) (by rw [hδ2, ← pow_mul, ← hpt, hσ])
        (fun i hi => by
          rw [hδ2, ← pow_mul] at hi
          have h := hfaith _ hi
          rw [hpt] at h
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) _) h)
        (by rw [← pow_mul, ← hpt, hε])
        (fun a => by
          rw [hδ2]
          exact pow_mul_eq ι σ u.val hu _ a)
    have hd : 2 ^ (s + if 2 = 2 then 1 else 0) = 2 ^ (s + 1) := by simp
    obtain ⟨x, hx⟩ := exists_norm_eq_root 2 s q (2 ^ (t - (s + 1))) Nat.prime_two hs0 hq
      (pow_pos (by norm_num) _) (by rw [hd, mul_comm, ← hpt]; exact hqt) z y τ
      (by rw [hd]; exact hz) hy hτz hτn hτf
    simp only [ite_true] at hx
    have hz0 : z ^ 2 ≠ 0 := pow_ne_zero _ (fun h => by
      have h1 := pow_orderOf_eq_one z
      rw [hz, h, zero_pow (pow_ne_zero _ two_ne_zero)] at h1
      exact zero_ne_one h1)
    have : NeZero (2 ^ (t - (s + 1))) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hn := split_bound ρ τ y (z ^ 2) x w hwc hwn hτn hτf hz0 hx
    calc 2 ^ t = 2 ^ (s + 1) * 2 ^ (t - (s + 1)) := hpt
      _ ≤ 2 ^ (s + 1) * (2 * l) := Nat.mul_le_mul_left _ (hn.trans hj)
      _ ≤ 8 * l * 2 ^ s := by
        rw [pow_succ]
        nlinarith [pow_pos (show 0 < 2 by norm_num) s]
  -- odd `p`
  have hd : p ^ (s + if p = 2 then 1 else 0) = p ^ s := by simp [hp2]
  have hpt : p ^ t = p ^ s * p ^ (t - s) := by rw [← pow_add, Nat.add_sub_cancel' hts.le]
  obtain ⟨x, hx⟩ := exists_norm_eq_root p s q (p ^ (t - s)) hp hs0 hq (pow_pos hp.pos _)
    (by rw [hd, mul_comm, ← hpt]; exact hqt) ε ξ (σ ^ p ^ s) (by rw [hd]; exact hord) hξ
    (hfixk _) (by rw [← pow_mul, ← hpt, hσ])
    (fun i hi => by
      rw [← pow_mul] at hi
      have h := hfaith _ hi
      rw [hpt] at h
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos s) h)
  simp only [hp2, ite_false, pow_one] at hx
  exact hfin s hts.le (hred s hts.le x hx) (by omega) (fun _ => le_rfl)

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
