/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Elements of maximal order in a rank-two prime-power group

For a prime `ℓ` and an integer `r ≥ 1`, the group `(ℤ/ℓ^r ℤ)²` has
`ℓ^r (ℓ^r - ℓ^(r-1)) + ℓ^(r-1) (ℓ^r - ℓ^(r-1))` elements of additive order exactly `ℓ^r`
(`card_prod_addOrderOf_eq_prime_pow`).

## References

* [A. Costache, B. Feigon, K. Lauter, M. Massierer and A. Puskás, *Ramanujan graphs in
  cryptography*][costache2018ramanujan]; published in *Research Directions in Number Theory
  (Women in Numbers IV)*, Association for Women in Mathematics Series, Springer, 2019,
  pp. 1–40 (not read; unverified).
-/

public section

namespace MathlibExt.GroupTheory.FiniteAbelian

/-- **Elements of maximal order in a rank-two prime-power group.** For a prime `ℓ` and an
integer `r ≥ 1`, the additive group `(ℤ/ℓ^r ℤ)²` has exactly
`ℓ^r (ℓ^r - ℓ^(r-1)) + ℓ^(r-1) (ℓ^r - ℓ^(r-1))` elements of additive order `ℓ^r`. The
subtraction is that of natural numbers, which here is exact since `ℓ^(r-1) ≤ ℓ^r`.

Source: [A. Costache, B. Feigon, K. Lauter, M. Massierer and A. Puskás, *Ramanujan graphs in
cryptography* (arXiv:1806.05709v2, §4, the proof of Lemma 4.6, p. 12, with `r` in place of
`m`)][costache2018ramanujan]; published in *Research Directions in Number Theory (Women in
Numbers IV)*, Association for Women in Mathematics Series, Springer, 2019, pp. 1–40 (not read;
unverified). -/
theorem card_prod_addOrderOf_eq_prime_pow {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : 1 ≤ r) :
    Nat.card {x : ZMod (ℓ ^ r) × ZMod (ℓ ^ r) // addOrderOf x = ℓ ^ r} =
      ℓ ^ r * (ℓ ^ r - ℓ ^ (r - 1)) + ℓ ^ (r - 1) * (ℓ ^ r - ℓ ^ (r - 1)) := by
  classical
  set n := ℓ ^ r with hn
  have : NeZero n := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  -- A divisor of `ℓ ^ r` equals `ℓ ^ r` exactly when it does not divide `ℓ ^ (r - 1)`.
  have top_iff : ∀ {d : ℕ}, d ∣ n → (d = n ↔ ¬ d ∣ ℓ ^ (r - 1)) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hℓ).1 hd
    rw [Nat.pow_dvd_pow_iff_le_right hℓ.one_lt, hn,
      Nat.pow_right_injective hℓ.two_le |>.eq_iff]
    omega
  have dvd_n : ∀ a : ZMod n, addOrderOf a ∣ n := fun a => by
    simpa [ZMod.card] using addOrderOf_dvd_card (x := a)
  -- A pair has order `ℓ ^ r` exactly when one of its coordinates does.
  have pair_iff : ∀ x : ZMod n × ZMod n,
      addOrderOf x = n ↔ addOrderOf x.1 = n ∨ addOrderOf x.2 = n := by
    intro x
    have hx : addOrderOf x ∣ n := by
      rw [Prod.addOrderOf]
      exact Nat.lcm_dvd (dvd_n x.1) (dvd_n x.2)
    rw [top_iff hx, top_iff (dvd_n x.1), top_iff (dvd_n x.2), Prod.addOrderOf, Nat.lcm_dvd_iff]
    tauto
  set A := (Finset.univ : Finset (ZMod n)).filter fun a => addOrderOf a = n with hA
  have cardA : A.card = n - ℓ ^ (r - 1) := by
    have h := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n) (d := n) (by simp [ZMod.card])
    rw [hA, h, hn, Nat.totient_prime_pow hℓ (by omega), Nat.mul_sub_one]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have cardAc : ((Finset.univ : Finset (ZMod n)).filter fun a => ¬ addOrderOf a = n).card =
      ℓ ^ (r - 1) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod n))) (fun a => addOrderOf a = n)
    rw [← hA, cardA, Finset.card_univ, ZMod.card] at h
    have hle : ℓ ^ (r - 1) ≤ n := Nat.pow_le_pow_right hℓ.pos (by omega)
    omega
  have split : (Finset.univ : Finset (ZMod n × ZMod n)).filter (fun x => addOrderOf x = n) =
      (A ×ˢ Finset.univ).disjUnion
        (((Finset.univ : Finset (ZMod n)).filter fun a => ¬ addOrderOf a = n) ×ˢ A)
        (by
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h₁ h₂
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, hA] at h₁ h₂
          exact h₂.1 h₁.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjUnion,
      Finset.mem_product, hA, pair_iff]
    tauto
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, split, Finset.card_disjUnion,
    Finset.card_product, Finset.card_product, cardA, cardAc, Finset.card_univ, ZMod.card]
  ring

end MathlibExt.GroupTheory.FiniteAbelian
