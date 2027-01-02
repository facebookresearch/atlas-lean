/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.Ring

/-!
# Smooth moduli in Lucas period sets

This module proves period membership and integral averages for the four families of
moduli formed from powers of two and three in Theorem 2.12.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.12.
-/

namespace MetaMathlibExt

private def residues (m : ℕ) (p q : ZMod m) : ℕ → ZMod m × ZMod m × ZMod m × ZMod m
  | 0 => (0, 1, 0, 0)
  | n + 1 =>
    let s := residues m p q n
    (s.2.1, p * s.2.1 - q * s.1, s.2.2.1 + s.2.1,
      s.2.2.2 + (p * s.2.1 - q * s.1))

private theorem residues_correct (params : LucasSequenceParams) (m n : ℕ) :
    residues m params.p params.q n =
      ((lucasU params n : ZMod m), (lucasU params (n + 1) : ZMod m),
        ((∑ i ∈ Finset.Icc 1 n, lucasU params i : ℤ) : ZMod m),
        ((∑ i ∈ Finset.Icc 1 n, lucasU params (i + 1) : ℤ) : ZMod m)) := by
  induction n with
  | zero => simp [residues, lucasU]
  | succ n ih =>
    simp only [residues, ih, lucasU_add_two, Nat.add_assoc,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    push_cast
    rfl

private theorem good_of_residues (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hq : IsCoprime (m : ℤ) params.q)
    (h : residues m params.p params.q m = (0, 1, 0, 0)) :
    m ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params m := by
  rw [residues_correct] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  refine ⟨⟨hm, hq, (lucasUPeriod_dvd_iff params m m).mpr ⟨?_, ?_⟩⟩,
    (lucasAllAveragesIntegral_iff_dvd_lucas_sums params m).mpr ⟨?_, ?_⟩⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₀
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    simp only [Int.cast_sub, Int.cast_one, h₁, sub_self]
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₂
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₃

private theorem residues_six : ∀ p q : ZMod 6,
    (p = 1 ∧ q = 1 ∨ p = 3 ∧ q = -1) → residues 6 p q 6 = (0, 1, 0, 0) := by
  decide +kernel

private theorem residues_twelve : ∀ p q : ZMod 12,
    (ZMod.cast p : ZMod 6) = 3 → (ZMod.cast q : ZMod 6) = 1 →
      residues 12 p q 12 = (0, 1, 0, 0) := by
  decide +kernel

private theorem residues_twenty_four : ∀ p q : ZMod 24,
    ((ZMod.cast p : ZMod 6) = 1 ∨ (ZMod.cast p : ZMod 6) = -1) →
      (ZMod.cast q : ZMod 6) = -1 →
      residues 24 p q 24 = (0, 1, 0, 0) := by
  decide +kernel

private theorem coprime_twenty_four (q : ℤ)
    (hq : q ≡ 1 [ZMOD 6] ∨ q ≡ -1 [ZMOD 6]) : IsCoprime (24 : ℤ) q := by
  have h6 : IsCoprime (6 : ℤ) q := by
    rcases hq with hq | hq
    · simpa only [sub_add_cancel] using
        IsCoprime.add_one_right_of_dvd (Int.modEq_iff_dvd.mp hq.symm)
    · have hd : (6 : ℤ) ∣ q + 1 := by
        simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hq.symm
      simpa only [add_sub_cancel_right] using IsCoprime.sub_one_right_of_dvd hd
  have h2 : IsCoprime (2 : ℤ) q :=
    h6.of_isCoprime_of_dvd_left (by decide)
  convert h6.mul_left (h2.mul_left h2) using 1
  rfl

private theorem good_mul_pow (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (ha : lucasAllAveragesIntegral params m)
    (hk : 0 < k) (hkm : k ∣ m) (t : ℕ) :
    m * k ^ t ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (m * k ^ t) := by
  induction t with
  | zero => simpa only [pow_zero, mul_one] using And.intro hm ha
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact lift_full_of_mem_lucasPeriodSet_of_dvd params (m * k ^ t) k ih.1 ih.2 hk
      (dvd_mul_of_dvd_left hkm _)

private theorem family_of_base (params : LucasSequenceParams) (s : ℕ) (hs : 1 ≤ s)
    (hb : 2 ^ s * 3 ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (2 ^ s * 3)) :
    ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + s) * 3 ^ (j + 1)) →
      n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n := by
  rintro n (rfl | ⟨i, j, rfl⟩)
  · refine ⟨⟨by decide, ?_, ?_⟩, fun w _ => ?_⟩
    · exact isCoprime_one_left
    · exact (lucasUPeriod_dvd_iff params 1 1).mpr ⟨one_dvd _, one_dvd _⟩
    · exact one_dvd _
  · have h2 : 2 ∣ 2 ^ s * 3 :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : s ≠ 0)) 3
    have h3 : 3 ∣ 2 ^ s * 3 * 2 ^ i := dvd_mul_of_dvd_left (dvd_mul_left 3 _) _
    have hi := good_mul_pow params (2 ^ s * 3) 2 hb.1 hb.2 (by decide) h2 i
    have hij := good_mul_pow params (2 ^ s * 3 * 2 ^ i) 3 hi.1 hi.2 (by decide) h3 j
    have heq : 2 ^ s * 3 * 2 ^ i * 3 ^ j = 2 ^ (i + s) * 3 ^ (j + 1) := by
      rw [pow_add, pow_add, pow_one]
      ring
    simpa only [heq] using hij

@[expose] public section

/-- **Members of $S(U)$ of the form $2^i 3^j$.** Let $P, Q$ be integers with $Q \ne 0$ such that
the Lucas pair $(P, Q)$ is nondegenerate, let $U = U(P, Q)$ be its Lucas sequence, write $a = P$
and $b = -Q$, and suppose $a + b - 1 \ne 0$. Call a positive integer $n$ good if $n$ lies in the
Lucas period set $S(U)$ (the positive integers $n$ coprime to $Q$ whose period $\pi_U(n)$ modulo
$n$ divides $n$) and $n$ divides $w_1 + \dots + w_n$ for every integer sequence $w$ with
$w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$. Then, for all integers $i, j \ge 0$: (i) if
$a \equiv \pm 1$ and $b \equiv 1 \pmod 6$, then $1$ and $2^{i+3} 3^{j+1}$ are good; (ii) if
$a \equiv 1$ and $b \equiv -1 \pmod 6$, then $1$ and $2^{i+1} 3^{j+1}$ are good; (iii) if
$a \equiv 3$ and $b \equiv -1 \pmod 6$, then $1$ and $2^{i+2} 3^{j+1}$ are good; (iv) if $e \ge 1$,
$a \equiv 3 \pmod 6$, $3^e$ divides $a$ but $3^{e+1}$ does not, and
$b \equiv 1 \pmod{2 \cdot 3^{e+1}}$, then $1$ and $2^{i+1} 3^{j+1}$ are good.

The paper's condition $\operatorname{rad}(n) \mid 6$ is implied by these forms of $n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.12
(`integers-2024-A36-thm-2-12`). -/
public theorem mem_lucasPeriodSet_of_two_three_smooth (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hab : params.p - params.q - 1 ≠ 0) :
    ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) → -params.q ≡ 1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 3) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (params.p ≡ 1 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 1) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (params.p ≡ 3 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 2) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (∀ e : ℕ, 1 ≤ e → params.p ≡ 3 [ZMOD 6] → (3 : ℤ) ^ e ∣ params.p →
      ¬ (3 : ℤ) ^ (e + 1) ∣ params.p → -params.q ≡ 1 [ZMOD 2 * 3 ^ (e + 1)] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 1) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n)
    := by
  have _ := hnd
  have _ := hab
  have hcast (a b : ℤ) (h : a ≡ b [ZMOD 6]) : (a : ZMod 6) = b :=
    (ZMod.intCast_eq_intCast_iff _ _ 6).mpr h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp hq
    have hq' : params.q ≡ -1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 3 (by decide)
    apply good_of_residues params 24 (by decide) (coprime_twenty_four params.q (Or.inr hq'))
    apply residues_twenty_four
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 24), Int.cast_one, Int.cast_neg] using
        hp.imp (hcast _ _) (hcast _ _)
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 24), Int.cast_neg, Int.cast_one] using
        hcast _ _ hq'
  · intro hp hq
    have hq' : params.q ≡ 1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 1 (by decide)
    apply good_of_residues params 6 (by decide)
      ((coprime_twenty_four params.q (Or.inl hq')).of_isCoprime_of_dvd_left (by decide))
    exact residues_six _ _ (Or.inl ⟨hcast _ _ hp, hcast _ _ hq'⟩)
  · intro hp hq
    have hq' : params.q ≡ 1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 2 (by decide)
    apply good_of_residues params 12 (by decide)
      ((coprime_twenty_four params.q (Or.inl hq')).of_isCoprime_of_dvd_left (by decide))
    apply residues_twelve
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 12), Int.cast_ofNat] using hcast _ _ hp
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 12), Int.cast_one] using hcast _ _ hq'
  · intro e he hp _ _ hq
    have h6 : (6 : ℤ) ∣ 2 * 3 ^ (e + 1) := by
      have h3 : (3 : ℤ) ∣ 3 ^ (e + 1) := dvd_pow_self 3 (by omega)
      simpa only [show (6 : ℤ) = 2 * 3 by rfl] using mul_dvd_mul_left 2 h3
    have hq' : params.q ≡ -1 [ZMOD 6] := by
      simpa only [neg_neg] using (hq.of_dvd h6).neg
    apply family_of_base params 1 (by decide)
    apply good_of_residues params 6 (by decide)
      ((coprime_twenty_four params.q (Or.inr hq')).of_isCoprime_of_dvd_left (by decide))
    exact residues_six _ _ (Or.inr ⟨hcast _ _ hp, hcast _ _ hq'⟩)

end

end MetaMathlibExt
