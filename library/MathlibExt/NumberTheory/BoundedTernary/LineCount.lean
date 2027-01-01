/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Counting square roots for a divisor of a difference of squares

Let `n ≠ 0` and `k` be integers and `d` a positive divisor of `4n² - k²`. If there is a
square root `u` of `n` modulo `d`, group all such roots `x` by `g = gcd(d, x - u)`.
Each group agrees modulo the least common multiple of `g` and `d / g`. The gcd of
these two factors divides both `2n` and `k - 2n`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

variable {d : ℕ} {n k x u : ℤ}

private lemma root_split (hd : d ≠ 0) (hx : x ^ 2 ≡ n [ZMOD d])
    (hu : u ^ 2 ≡ n [ZMOD d]) :
    let g := Int.gcd d (x - u)
    g ∣ d ∧ u ≡ x [ZMOD g] ∧ -u ≡ x [ZMOD ↑(d / g)] := by
  refine ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..),
    Int.modEq_of_dvd (Int.gcd_dvd_right ..), ?_⟩
  rw [Int.natCast_div]
  apply Int.ModEq.cancel_left_div_gcd (by omega : 0 < (d : ℤ))
  rw [Int.modEq_iff_dvd, show (x - u) * x - (x - u) * -u = x ^ 2 - u ^ 2 by ring]
  exact (hu.trans hx.symm).dvd

private lemma common_factor_dvd {g : ℕ} (hg : g ∣ d)
    (hk : (d : ℤ) ∣ 4 * n ^ 2 - k ^ 2) (hx : x ^ 2 ≡ n [ZMOD d])
    (h₁ : u ≡ x [ZMOD g]) (h₂ : -u ≡ x [ZMOD ↑(d / g)]) :
    Nat.gcd g (d / g) ∣ Int.gcd (2 * n) (k - 2 * n) := by
  let h := Nat.gcd g (d / g)
  have hleft : (h : ℤ) ∣ g := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)
  have hright : (h : ℤ) ∣ ↑(d / g) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)
  have hsq : (h : ℤ) ^ 2 ∣ d := by
    rw [sq]
    simpa only [← Int.natCast_mul, Nat.mul_div_cancel' hg] using mul_dvd_mul hleft hright
  have htwo : (h : ℤ) ∣ 2 * x := by
    rw [show 2 * x = (x - u) + (x - -u) by ring]
    exact dvd_add (hleft.trans h₁.dvd) (hright.trans h₂.dvd)
  have hdn : (h : ℤ) ∣ 2 * n := by
    apply ((hx.mul_left 2).of_dvd (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hsq)).dvd_iff.mp
    rw [sq, ← mul_assoc]
    exact dvd_mul_of_dvd_left htwo _
  have hdk : (h : ℤ) ∣ k := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [show k ^ 2 = (2 * n) ^ 2 - (4 * n ^ 2 - k ^ 2) by ring]
    exact dvd_sub (pow_dvd_pow_of_dvd hdn _) (hsq.trans hk)
  exact Int.dvd_gcd hdn (dvd_sub hdk hdn)

/-- Let `n,k` be integers with `n ≠ 0`. For any positive natural divisor `d` of
`4n² - k²`, the number of roots of `x² = n` modulo `d` is at most the number of
positive divisors of `d` times `gcd(2n, k - 2n)`. -/
public theorem card_sq_roots_le (hd : d ≠ 0) (hn : n ≠ 0)
    (hk : (d : ℤ) ∣ 4 * n ^ 2 - k ^ 2) :
    Nat.card {x : ZMod d // x ^ 2 = (n : ZMod d)} ≤
      d.divisors.card * Int.gcd (2 * n) (k - 2 * n) := by
  let : NeZero d := ⟨hd⟩
  let S := {x : ZMod d // x ^ 2 = (n : ZMod d)}
  rcases isEmpty_or_nonempty S with h | hu
  · change Nat.card S ≤ _
    simp
  obtain ⟨u⟩ := hu
  let g (x : S) := Int.gcd d ((x.val.val : ℤ) - u.val.val)
  let L (a : ℕ) := a.lcm (d / a)
  let G := Int.gcd (2 * n) (k - 2 * n)
  have root (x : S) : (x.val.val : ℤ) ^ 2 ≡ n [ZMOD d] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, x.property]
  have split (x : S) := root_split hd (root x) (root u)
  have hlt (x : S) : x.val.val / L (g x) < G := by
    obtain ⟨hg, h₁, h₂⟩ := split x
    have hpos : 0 < g x := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hd)
    have hl : 0 < L (g x) := Nat.lcm_pos hpos
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hg) hpos)
    have he : Nat.gcd (g x) (d / g x) ≤ G :=
      Nat.le_of_dvd (Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero (by decide) hn))
        (common_factor_dvd hg hk (root x) h₁ h₂)
    rw [Nat.div_lt_iff_lt_mul hl]
    exact (ZMod.val_lt _).trans_le (calc
      d = Nat.gcd (g x) (d / g x) * L (g x) := by
        rw [show L (g x) = Nat.lcm (g x) (d / g x) from rfl, Nat.gcd_mul_lcm,
          Nat.mul_div_cancel' hg]
      _ ≤ _ := Nat.mul_le_mul_right _ he)
  let label (x : S) : (↥d.divisors) × Fin G :=
    (⟨g x, Nat.mem_divisors.mpr ⟨(split x).1, hd⟩⟩, ⟨_, hlt x⟩)
  have inj : Function.Injective label := by
    intro x y he
    have hg : g x = g y := congrArg (fun l => l.1.val) he
    have hdiv : x.val.val / L (g x) = y.val.val / L (g y) :=
      congrArg (fun l => l.2.val) he
    rw [hg] at hdiv
    have ha : (u.val.val : ℤ) ≡ x.val.val [ZMOD ↑(g x)] := (split x).2.1
    have hb : -(u.val.val : ℤ) ≡ x.val.val [ZMOD ↑(d / g x)] := (split x).2.2
    rw [hg] at ha hb
    have hm := Int.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨ha.symm.trans (split y).2.1, hb.symm.trans (split y).2.2⟩
    rw [Int.lcm_natCast_natCast, Int.natCast_modEq_iff] at hm
    apply Subtype.ext
    apply ZMod.val_injective d
    change x.val.val % L (g y) = y.val.val % L (g y) at hm
    exact (Nat.mod_add_div x.val.val (L (g y))).symm.trans
      (by rw [hm, hdiv, Nat.mod_add_div])
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Nat.card_le_card_of_injective label inj

end MathlibExt.NumberTheory.BoundedTernary
