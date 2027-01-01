/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The number of ideals of a given norm is multiplicative

* `Ideal.natCard_absNorm_eq_mul_of_coprime`: in a Dedekind domain that is a free `ℤ`-module of
  finite rank, such as the ring of integers of a number field, the number of ideals of absolute
  norm `m * n` is the product of the numbers of ideals of norm `m` and of norm `n` when `m` and `n`
  are coprime.

An ideal `I` of norm `m * n` contains `m * n`, so it is the product of the coprime ideals
`I + (m)` and `I + (n)`, whose norms divide powers of `m` and of `n` and so are `m` and `n`.
Conversely, for ideals `J` and `L` of norms `m` and `n`, adding `(m)` to `J * L` recovers `J`, and
adding `(n)` recovers `L`. So `I ↦ (I + (m), I + (n))` is a bijection, with inverse
`(J, L) ↦ J * L`.

This is the multiplicativity of the coefficients of the Dedekind zeta function
`NumberField.dedekindZeta`, an L-series over these counts.
-/

@[expose] public section

open Ideal

universe u

variable {S : Type u} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]

-- For an ideal `I` of norm `m * n` with `m`, `n` coprime, `I` is the product of `I + (m)` and
-- `I + (n)`, of norms `m` and `n`.
private lemma mul_sup_eq_and_absNorm {I : Ideal S} {m n : ℕ} (h : m.Coprime n)
    (hI : absNorm I = m * n) :
    (I ⊔ span {(m : S)}) * (I ⊔ span {(n : S)}) = I ∧
      absNorm (I ⊔ span {(m : S)}) = m ∧ absNorm (I ⊔ span {(n : S)}) = n := by
  set A := I ⊔ span {(m : S)}
  set B := I ⊔ span {(n : S)}
  have hcop : A ⊔ B = ⊤ := eq_top_iff.2
    (((isCoprime_span_singleton_iff _ _).2 (h.cast (R := S))).sup_eq.symm.le.trans
      (sup_le_sup le_sup_right le_sup_right))
  have hAB : A * B = I := by
    refine le_antisymm ?_ ?_
    · have hmn : ((m * n : ℕ) : S) ∈ I := hI ▸ absNorm_mem I
      simp only [A, B, Ideal.sup_mul, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
      rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem, ← Nat.cast_mul]
      exact hmn
    · rw [mul_eq_inf_of_isCoprime ((Ideal.isCoprime_iff_sup_eq).2 hcop)]
      exact le_inf le_sup_left le_sup_left
  have hnorm : absNorm A * absNorm B = m * n := by rw [← map_mul, hAB, hI]
  have hAm : absNorm A ∣ m ^ Module.finrank ℤ S :=
    absNorm_span_natCast (S := S) m ▸ absNorm_dvd_absNorm_of_le le_sup_right
  have hBn : absNorm B ∣ n ^ Module.finrank ℤ S :=
    absNorm_span_natCast (S := S) n ▸ absNorm_dvd_absNorm_of_le le_sup_right
  have hA : absNorm A ∣ m := by
    have hc : (absNorm A).Coprime n :=
      Nat.Coprime.coprime_dvd_left hAm (Nat.Coprime.pow_left _ h)
    exact hc.dvd_of_dvd_mul_right (hnorm ▸ dvd_mul_right _ _)
  have hB : absNorm B ∣ n := by
    have hc : (absNorm B).Coprime m :=
      Nat.Coprime.coprime_dvd_left hBn (Nat.Coprime.pow_left _ h.symm)
    exact hc.dvd_of_dvd_mul_left (hnorm ▸ dvd_mul_left _ _)
  exact ⟨hAB,
    Nat.dvd_antisymm hA ((h.of_dvd_right hB).dvd_mul_right.1 (hnorm ▸ dvd_mul_right _ _)),
    Nat.dvd_antisymm hB ((h.symm.of_dvd_right hA).dvd_mul_left.1 (hnorm ▸ dvd_mul_left _ _))⟩

-- For ideals `J`, `L` of coprime norms `m`, `n`, adding `(m)` to `J * L` recovers `J`.
omit [Module.Free ℤ S] [Module.Finite ℤ S] in
private lemma mul_sup_span_eq {J L : Ideal S} {m n : ℕ} (h : m.Coprime n) (hJ : absNorm J = m)
    (hL : absNorm L = n) : J * L ⊔ span {(m : S)} = J := by
  have hmJ : span {(m : S)} ≤ J := hJ ▸ span_singleton_absNorm_le J
  have hnL : span {(n : S)} ≤ L := hL ▸ span_singleton_absNorm_le L
  refine le_antisymm (sup_le (Ideal.mul_le_inf.trans inf_le_left) hmJ) ?_
  have htop : L ⊔ span {(m : S)} = ⊤ := eq_top_iff.2
    (((isCoprime_span_singleton_iff _ _).2 (h.symm.cast (R := S))).sup_eq.symm.le.trans
      (sup_le_sup_right hnL _))
  calc J = J * (L ⊔ span {(m : S)}) := by rw [htop, Ideal.mul_top]
    _ = J * L ⊔ J * span {(m : S)} := Ideal.mul_sup _ _ _
    _ ≤ J * L ⊔ span {(m : S)} := sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

/-- **The number of ideals of a given norm is multiplicative.** In a Dedekind domain `S` that is a
free `ℤ`-module of finite rank, such as the ring of integers of a number field, the number of
ideals of absolute norm `m * n`, for coprime `m` and `n`, is the product of the numbers of ideals
of norm `m` and of norm `n`. -/
theorem Ideal.natCard_absNorm_eq_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    Nat.card {I : Ideal S // absNorm I = m * n} =
      Nat.card {I : Ideal S // absNorm I = m} * Nat.card {I : Ideal S // absNorm I = n} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun I => (⟨I.1 ⊔ span {(m : S)}, (mul_sup_eq_and_absNorm h I.2).2.1⟩,
        ⟨I.1 ⊔ span {(n : S)}, (mul_sup_eq_and_absNorm h I.2).2.2⟩)
      invFun := fun JL => ⟨JL.1.1 * JL.2.1, by rw [map_mul, JL.1.2, JL.2.2]⟩
      left_inv := fun I => Subtype.ext (mul_sup_eq_and_absNorm h I.2).1
      right_inv := fun JL => Prod.ext (Subtype.ext (mul_sup_span_eq h JL.1.2 JL.2.2))
        (Subtype.ext ?_) }
  change JL.1.1 * JL.2.1 ⊔ span {(n : S)} = JL.2.1
  rw [mul_comm]
  exact mul_sup_span_eq h.symm JL.2.2 JL.1.2
