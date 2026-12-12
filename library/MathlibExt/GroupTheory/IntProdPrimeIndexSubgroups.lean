/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# The subgroups of prime index of `ℤ × ℤ`

For a prime `p`, the subgroups of index `p` of `ℤ × ℤ` are exactly the `p + 1` subgroups
`{(m, n) | p ∣ n}` and `{(m, n) | p ∣ m - k n}`, `0 ≤ k < p`
(`AddSubgroup.primeIndexOfIntProd`, `AddSubgroup.bijective_primeIndexOfIntProd`).

A subgroup `H` of index `p` contains `p (ℤ × ℤ)`. If `(1, 0) ∈ H`, then `H` contains
`{(m, n) | p ∣ n}`; otherwise `(1, 0)` generates the quotient, of prime order, so
`(0, 1) ≡ m (1, 0)` and `H` contains `(k, 1)` for `k = -m mod p`, hence `{(m, n) | p ∣ m - k n}`.
Two subgroups of index `p`, one inside the other, are equal.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 20,
  Lemma 20.2 and its proof, p. 2.
-/

@[expose] public section

namespace AddSubgroup

/-- The subgroups `{(m, n) | p ∣ n}` (for `none`) and `{(m, n) | p ∣ m - k n}` (for `some k`) of
`ℤ × ℤ`, the kernels of `(m, n) ↦ n` and `(m, n) ↦ m - k n` modulo `p`. When `p` is prime, these
are the `p + 1` subgroups of index `p`, each listed once
(`AddSubgroup.bijective_primeIndexOfIntProd`). -/
def primeIndexOfIntProd (p : ℕ) : Option (Fin p) → AddSubgroup (ℤ × ℤ)
  | none => (Int.castAddHom (ZMod p)).comp (AddMonoidHom.snd ℤ ℤ) |>.ker
  | some k => ((Int.castAddHom (ZMod p)).comp
      (AddMonoidHom.fst ℤ ℤ - (k : ℤ) • AddMonoidHom.snd ℤ ℤ)).ker

/-- Membership in `AddSubgroup.primeIndexOfIntProd p none`: `p ∣ n`. -/
theorem mem_primeIndexOfIntProd_none {p : ℕ} (x : ℤ × ℤ) :
    x ∈ primeIndexOfIntProd p none ↔ (p : ℤ) ∣ x.2 := by
  simp [primeIndexOfIntProd, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Membership in `AddSubgroup.primeIndexOfIntProd p (some k)`: `p ∣ m - k n`. -/
theorem mem_primeIndexOfIntProd_some {p : ℕ} (k : Fin p) (x : ℤ × ℤ) :
    x ∈ primeIndexOfIntProd p (some k) ↔ (p : ℤ) ∣ x.1 - k * x.2 := by
  simp [primeIndexOfIntProd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For `p ≠ 0`, each `AddSubgroup.primeIndexOfIntProd p i` has index `p`. -/
theorem index_primeIndexOfIntProd (p : ℕ) [NeZero p] (i : Option (Fin p)) :
    (primeIndexOfIntProd p i).index = p := by
  cases i with
  | none =>
    rw [primeIndexOfIntProd, index_ker, AddMonoidHom.range_eq_top.mpr, AddSubgroup.card_top,
      Nat.card_zmod]
    · exact fun z => ⟨(0, z.val), by simp⟩
  | some k =>
    rw [primeIndexOfIntProd, index_ker, AddMonoidHom.range_eq_top.mpr, AddSubgroup.card_top,
      Nat.card_zmod]
    · exact fun z => ⟨(z.val, 0), by simp⟩

/-- Two subgroups of the same finite index, one inside the other, are equal. -/
private theorem eq_of_le_of_index {S H : AddSubgroup (ℤ × ℤ)} (hSH : S ≤ H) {p : ℕ} (hp : p ≠ 0)
    (hS : S.index = p) (hH : H.index = p) : S = H := by
  have h := relIndex_mul_index hSH
  rw [hS, hH] at h
  have h1 : S.relIndex H = 1 := by
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) (h.trans (one_mul p).symm)
    exact this
  exact le_antisymm hSH (relIndex_eq_one.mp h1)

/-- **The subgroups of prime index of `ℤ × ℤ`.** Let `p` be a prime. The `p + 1` subgroups
`{(m, n) | p ∣ n}` and `{(m, n) | p ∣ m - k n}`, `0 ≤ k < p`, of `ℤ × ℤ`
(`AddSubgroup.primeIndexOfIntProd p`), that is, `ℤ(1, 0) + ℤ(0, p)` and `ℤ(p, 0) + ℤ(k, 1)`, are
exactly the subgroups of index `p`, each counted once: `i ↦ primeIndexOfIntProd p i` is a
bijection from `Option (Fin p)` onto the subgroups of index `p`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 20,
Lemma 20.2 and its proof, p. 2. -/
theorem bijective_primeIndexOfIntProd (p : ℕ) [hp : Fact p.Prime] :
    Function.Bijective (fun i : Option (Fin p) =>
      (⟨primeIndexOfIntProd p i, index_primeIndexOfIntProd p i⟩ :
        {H : AddSubgroup (ℤ × ℤ) // H.index = p})) := by
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : p ≠ 0 := hp.out.ne_zero
  refine ⟨fun i j hij => ?_, fun ⟨H, hH⟩ => ?_⟩
  · have hij : primeIndexOfIntProd p i = primeIndexOfIntProd p j := congrArg Subtype.val hij
    have key : ∀ x, x ∈ primeIndexOfIntProd p i ↔ x ∈ primeIndexOfIntProd p j := fun x => by
      rw [hij]
    have hndvd : ¬ (p : ℤ) ∣ 1 := fun h => by
      have := Int.le_of_dvd one_pos h; omega
    rcases i with _ | k <;> rcases j with _ | k'
    · rfl
    · have := (key (1, 0)).mp (by simp [mem_primeIndexOfIntProd_none])
      rw [mem_primeIndexOfIntProd_some, mul_zero, sub_zero] at this
      exact absurd this hndvd
    · have := (key (1, 0)).mpr (by simp [mem_primeIndexOfIntProd_none])
      rw [mem_primeIndexOfIntProd_some, mul_zero, sub_zero] at this
      exact absurd this hndvd
    · have := (key ((k : ℤ), 1)).mp (by simp [mem_primeIndexOfIntProd_some])
      simp only [mem_primeIndexOfIntProd_some, mul_one] at this
      have hk := k.isLt
      have hk' := k'.isLt
      have : (k : ℤ) - k' = 0 := by
        obtain ⟨c, hc⟩ := this
        rcases lt_trichotomy c 0 with h | h | h
        · nlinarith
        · rw [h, mul_zero] at hc; exact hc
        · nlinarith
      congr 1
      exact Fin.ext (by omega)
  · have hpH : ∀ x : ℤ × ℤ, (p : ℤ) • x ∈ H := fun x => by
      have := nsmul_index_mem H x
      rw [hH] at this
      simpa [natCast_zsmul] using this
    have hcard : Nat.card ((ℤ × ℤ) ⧸ H) = p := by rw [← index_eq_card, hH]
    have : Fact (Nat.card ((ℤ × ℤ) ⧸ H)).Prime := ⟨hcard ▸ hp.out⟩
    by_cases h10 : ((1, 0) : ℤ × ℤ) ∈ H
    · refine ⟨none, Subtype.ext (eq_of_le_of_index (fun x hx => ?_) hp0
        (index_primeIndexOfIntProd p none) hH)⟩
      rw [mem_primeIndexOfIntProd_none] at hx
      obtain ⟨c, hc⟩ := hx
      have : x = x.1 • ((1, 0) : ℤ × ℤ) + c • ((p : ℤ) • ((0, 1) : ℤ × ℤ)) := by
        ext <;> simp [hc, mul_comm]
      rw [this]
      exact add_mem (zsmul_mem h10 _) (zsmul_mem (hpH _) _)
    · have hv : (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) ≠ 0 := by
        rwa [Ne, QuotientAddGroup.eq_zero_iff]
      have htop : AddSubgroup.zmultiples (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) = ⊤ := by
        rcases eq_bot_or_eq_top_of_prime_card
            (AddSubgroup.zmultiples (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H)) with h | h
        · exact absurd ((AddSubgroup.zmultiples_eq_bot).mp h) hv
        · exact h
      obtain ⟨m, hm⟩ : (((0, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) ∈
          AddSubgroup.zmultiples (((1, 0) : ℤ × ℤ) : (ℤ × ℤ) ⧸ H) := htop ▸ AddSubgroup.mem_top _
      have hm' : ((-m, 1) : ℤ × ℤ) ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]
        have : ((-m, 1) : ℤ × ℤ) = ((0, 1) : ℤ × ℤ) - m • ((1, 0) : ℤ × ℤ) := by ext <;> simp
        rw [this, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, ← hm, sub_self]
      have hppos : (0 : ℤ) < p := by omega
      set k : Fin p := ⟨(-m % (p : ℤ)).toNat, by
        have := Int.emod_lt_of_pos (-m) hppos
        have := Int.emod_nonneg (-m) hppos.ne'
        omega⟩ with hk
      have hkval : ((k : ℕ) : ℤ) = -m % (p : ℤ) := by
        simp only [hk]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ hppos.ne')
      have hk1 : (((k : ℕ) : ℤ), (1 : ℤ)) ∈ H := by
        have : ((((k : ℕ) : ℤ), (1 : ℤ)) : ℤ × ℤ) =
            ((-m, 1) : ℤ × ℤ) + (-(-m / (p : ℤ))) • ((p : ℤ) • ((1, 0) : ℤ × ℤ)) := by
          ext
          · simp only [hkval, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
            have := Int.emod_add_mul_ediv (-m) p
            linarith
          · simp
        rw [this]
        exact add_mem hm' (zsmul_mem (hpH _) _)
      refine ⟨some k, Subtype.ext (eq_of_le_of_index (fun x hx => ?_) hp0
        (index_primeIndexOfIntProd p (some k)) hH)⟩
      rw [mem_primeIndexOfIntProd_some] at hx
      obtain ⟨c, hc⟩ := hx
      have : x = x.2 • ((((k : ℕ) : ℤ), (1 : ℤ)) : ℤ × ℤ) + c • ((p : ℤ) • ((1, 0) : ℤ × ℤ)) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
          linarith
        · simp
      rw [this]
      exact add_mem (zsmul_mem hk1 _) (zsmul_mem (hpH _) _)

end AddSubgroup
