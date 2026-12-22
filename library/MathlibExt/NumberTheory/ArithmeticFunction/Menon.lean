/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Basic

/-!
# Menon's identity with a shift

## References

* L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*,
  arXiv:2110.07271v1, (1.1), Lemma 2.1, (4.4).
-/

namespace Nat
open Finset

private lemma fiber_weight {n d : ℕ} [NeZero n] (hd : d ∣ n) (s : ℤ) :
    (∑ a : (ZMod n)ˣ, if (d : ℤ) ∣ ((a : ZMod n).val : ℤ) - s then d.totient else 0) =
      if IsCoprime (d : ℤ) s then n.totient else 0 := by
  classical
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  let f := ZMod.unitsMap hd
  have hiff (a : (ZMod n)ˣ) : (d : ℤ) ∣ ((a : ZMod n).val : ℤ) - s ↔
      (f a : ZMod d) = s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    have he := congrArg (ZMod.castHom hd (ZMod d)) (ZMod.natCast_zmod_val (a : ZMod n))
    change _ ↔ ZMod.castHom hd (ZMod d) (a : ZMod n) = s
    simpa only [map_natCast] using (congrArg (fun x : ZMod d => x = s) he).to_iff
  simp_rw [hiff]
  by_cases h : IsCoprime (d : ℤ) s
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_intCast_iff_isCoprime s d).2 h
    rw [ite_eq_left h, ← hu]
    simp only [Units.val_inj]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : #(univ.filter fun a => f a = u) = Nat.card f.ker := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (ZMod.unitsMap_surjective hd) u)
    rw [hc]
    simp only [Nat.cast_id]
    simpa only [f, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using
      Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro a _
    have he : (f a : ZMod d) ≠ (s : ZMod d) := fun e =>
      h ((ZMod.isUnit_intCast_iff_isCoprime s d).1 (e ▸ (f a).isUnit))
    simp [he]

open scoped Classical in
/-- **Shifted Menon identity.** For $n>0$ and $s\in\mathbb Z$, the sum of $\gcd(a-s,n)$ over
reduced residues $a$ modulo $n$ equals $\varphi(n)$ times the number of positive divisors of
$n$ coprime to $s$.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §4.2, (4.4), p. 26. -/
public theorem sum_gcd_sub_units (n : ℕ) [NeZero n] (s : ℤ) :
    (∑ a : (ZMod n)ˣ, Int.gcd (((a : ZMod n).val : ℤ) - s) n) =
      n.totient * #(n.divisors.filter fun d : ℕ => Int.gcd (d : ℤ) s = 1) := by
  classical
  have hdvd (x : ℤ) {d : ℕ} (hd : d ∣ n) : d ∣ Int.gcd x n ↔ (d : ℤ) ∣ x := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨fun h => h.trans (Int.gcd_dvd_left _ _),
      fun h => Int.dvd_coe_gcd h (Int.natCast_dvd_natCast.mpr hd)⟩
  have hsum (x : ℤ) : Int.gcd x n = ∑ d ∈ n.divisors, if (d : ℤ) ∣ x then d.totient else 0 := by
    rw [← sum_filter, ← Nat.sum_totient (Int.gcd x n)]
    congr 1
    ext d
    have hgn : Int.gcd x n ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hg0 : Int.gcd x n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hgn
    simp only [mem_filter, Nat.mem_divisors, hg0, NeZero.ne n, ne_eq, not_false_eq_true, and_true]
    exact ⟨fun h => ⟨h.trans hgn, (hdvd x (h.trans hgn)).1 h⟩, fun h => (hdvd x h.1).2 h.2⟩
  simp_rw [hsum]
  rw [sum_comm]
  trans ∑ d ∈ n.divisors, if IsCoprime (d : ℤ) s then n.totient else 0
  · exact sum_congr rfl fun d hd => fiber_weight (Nat.dvd_of_mem_divisors hd) s
  · rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    congr 2

/-- **Menon's identity.** For $n>0$, summing $\gcd(a-1,n)$ over the reduced residues $a$
modulo $n$ gives $\varphi(n)\tau(n)$, where $\tau(n)$ counts the positive divisors of $n$.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §1.1, (1.1), p. 3. -/
public theorem menon_identity (n : ℕ) [NeZero n] :
    (∑ a : (ZMod n)ˣ, Int.gcd (((a : ZMod n).val : ℤ) - 1) n) = n.totient * #n.divisors := by
  simpa using sum_gcd_sub_units n 1

end Nat
