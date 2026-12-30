/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residues and digit expansions in a rational base

The integer residues modulo the numerator represent the quotient by the base. To expand a
multiple of the denominator, choose one digit in the required residue class and divide out the
base. The choice of representative matters for termination.
-/

namespace RationalBase

open Polynomial

variable {a b : ℤ}

-- A power of the denominator clears the denominator of any polynomial value.
private theorem clear_value (a : ℤ) (hb : b ≠ 0) (P : ℤ[X]) :
    ∃ (n : ℕ) (z : ℤ), (b : ℚ) ^ n * eval₂ (Int.castRingHom ℚ) (a / (b : ℚ)) P = z := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨m, s, hs⟩ := hp
    obtain ⟨n, t, ht⟩ := hq
    refine ⟨m + n, b ^ n * s + b ^ m * t, ?_⟩
    rw [eval₂_add, pow_add]
    push_cast
    rw [← hs, ← ht]
    ring
  | monomial n c =>
    refine ⟨n, c * a ^ n, ?_⟩
    rw [eval₂_monomial, div_pow, Int.coe_castRingHom]
    push_cast
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp

/-- **Residues modulo a rational base.**
For coprime integers $a,b$ with $b\ne 0$, let $\alpha=a/b$ and let $R=\mathbb Z[\alpha]$ be
the ring of values of integer polynomials at $\alpha$. Then the inclusion of the integers gives
a ring isomorphism from $\mathbb Z/a\mathbb Z$ to $R/\alpha R$. The modulus in Lean is $|a|$.
This includes expanding bases with $a>|b|\ge 1$.

See also S. Akiyama, J. M. Thuswaldner and T. Zaïmi, Comments on the height reducing property II,
Indagationes Mathematicae (N.S.) 26 (2015), 28–39; arXiv:1403.7480v1 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem exists_residue_equiv (hb : b ≠ 0) (h : IsCoprime a b) :
    let α := (a : ℚ) / b
    let R := (eval₂RingHom (Int.castRingHom ℚ) α).range
    let x : R := ⟨α, X, by simp⟩
    let J := Ideal.span ({x} : Set R)
    ∃ e : ZMod a.natAbs ≃+* (R ⧸ J), ∀ z : ℤ, e z = Ideal.Quotient.mk J (z : R) := by
  intro α R x J
  let ev := eval₂RingHom (Int.castRingHom ℚ) α
  let f := (Ideal.Quotient.mk J).comp (Int.castRingHom R)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, rfl⟩ := ev.rangeRestrict_surjective z
    refine ⟨P.coeff 0, ?_⟩
    change Ideal.Quotient.mk J (P.coeff 0 : R) = Ideal.Quotient.mk J (ev.rangeRestrict P)
    have hx : ev.rangeRestrict X = x := by apply Subtype.ext; simp [ev, x]
    have hc (c : ℤ) : ev.rangeRestrict (C c) = (c : R) := by
      apply Subtype.ext
      simp [ev]
    have hz : Ideal.Quotient.mk J x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton x))
    conv_rhs => rw [← X_mul_divX_add P, map_add, map_mul, hx, hc, map_add, map_mul, hz,
      zero_mul, zero_add]
  have hker : RingHom.ker f = Ideal.span ({a} : Set ℤ) := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk J (z : R) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨P, rfl⟩ := ev.rangeRestrict_surjective y
      obtain ⟨n, c, hc⟩ := clear_value a hb P
      replace hy := congrArg R.subtype hy
      change (z : ℚ) = α * ev P at hy
      change (b : ℚ) ^ n * ev P = c at hc
      apply (h.pow_right (n := n + 1)).dvd_of_dvd_mul_right
      refine ⟨c, ?_⟩
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hy, ← hc, pow_succ]
      dsimp only [α]
      field_simp
    · rintro ⟨z, rfl⟩
      refine ⟨(b : R) * z, ?_⟩
      apply Subtype.ext
      change ((a * z : ℤ) : ℚ) = (a / (b : ℚ)) * ((b : ℚ) * z)
      push_cast
      field_simp
  let e := (Int.quotientSpanEquivZMod a).symm.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs))
  exact ⟨e, fun z => (map_intCast e z).trans (map_intCast (Ideal.Quotient.mk J) z).symm⟩

-- Break ties in absolute value by putting a negative integer before its positive opposite.
private def digitRank (k : ℤ) := 2 * k.natAbs + if 0 < k then 1 else 0

-- A digit for a positive denominator cannot be a nonzero multiple of a-b. This rules out
-- the only possible nonzero fixed point of the step on denominator multiples.
private theorem smaller (ha : |b| < a) (hb : 1 ≤ |b|) (h : IsCoprime a b) (hne : a ≠ b + 1)
    {k r : ℤ} (hk : k ≠ 0) (hr : r ∈ Set.Ico 0 a) (ht : a ∣ k * b - r) :
    let d := if 0 < b ∧ 0 < r ∧ a - b ∣ r then r - a else r
    ∃ q : ℤ, k * b = d + a * q ∧ digitRank q < digitRank k := by
  intro d
  obtain ⟨hr₀, hra⟩ := hr
  have ha₀ : 0 < a := by omega
  obtain ⟨hba, hab⟩ := abs_lt.mp ha
  have hb' : b ≠ 0 := abs_pos.mp (by omega)
  have hd : -a < d ∧ d < a := by unfold d; split <;> omega
  have hdvd : a ∣ k * b - d := by
    unfold d
    split
    · rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact dvd_add ht (dvd_refl a)
    · exact ht
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, by linarith, ?_⟩
  have hup : a * q < k * b + a := by omega
  have hlo : k * b - a < a * q := by omega
  by_cases hp : 0 < b
  · have hdiff : q ≠ k := by
      intro heq
      subst q
      have he : d = (a - b) * -k := by linarith
      have hd₀ : d ≠ 0 := by rw [he]; exact mul_ne_zero (by omega) (by omega)
      have hdiv : a - b ∣ d := ⟨-k, he⟩
      by_cases hs : 0 < b ∧ 0 < r ∧ a - b ∣ r
      · rw [show d = r - a from ite_eq_left hs] at hdiv
        have hx : a - b ∣ a := by simpa using dvd_sub hs.2.2 hdiv
        have hy : a - b ∣ b := by simpa using dvd_sub hx (dvd_refl (a - b))
        have := Int.isUnit_iff.mp (h.isUnit_of_dvd' hx hy)
        omega
      · rw [show d = r from ite_eq_right hs] at hdiv hd₀
        exact hs ⟨hp, by omega, hdiv⟩
    unfold digitRank
    rcases lt_or_gt_of_ne hk with hn | hn
    · have h₁ : q ≤ 0 := by nlinarith
      have h₂ : k ≤ q := by nlinarith
      split_ifs <;> omega
    · have h₁ : 0 ≤ q := by nlinarith
      have h₂ : q ≤ k := by nlinarith
      split_ifs <;> omega
  · have hd₀ : 0 ≤ d := by simp [d, hp, hr₀]
    have hb₀ : b < 0 := by omega
    unfold digitRank
    rcases lt_or_gt_of_ne hk with hn | hn
    · have h₁ : 0 ≤ q := by nlinarith
      have h₂ : q < -k := by nlinarith
      split_ifs <;> omega
    · have h₁ : q < 0 := by nlinarith
      have h₂ : -k ≤ q := by nlinarith
      split_ifs <;> omega

/-- **Finite digit expansions of multiples of the denominator.**
Let $a,b$ be coprime integers with $a>|b|\ge 1$ and $a\ne b+1$. For $b<0$ take the digits
$0,\ldots,a-1$. For $b>0$ replace each positive multiple $r$ of $a-b$ among them by $r-a$.
Every integer multiple of $b$ is a finite sum of nonnegative powers of $a/b$ with these digits.

See also S. Akiyama, J. M. Thuswaldner and T. Zaïmi, Comments on the height reducing property II,
Indagationes Mathematicae (N.S.) 26 (2015), 28–39; arXiv:1403.7480v1 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem exists_digit_expansion (ha : |b| < a) (hb : 1 ≤ |b|) (h : IsCoprime a b)
    (hne : a ≠ b + 1) :
    let α := (a : ℚ) / b
    let digit := fun r : ℤ => if 0 < b ∧ 0 < r ∧ a - b ∣ r then r - a else r
    let S := digit '' Set.Ico (0 : ℤ) a
    ∀ k : ℤ, ∃ (n : ℕ) (d : Fin (n + 1) → ℤ), (∀ i, d i ∈ S) ∧
      ((k * b : ℤ) : ℚ) = ∑ i, (d i : ℚ) * α ^ i.val := by
  intro α digit S k
  have ha₀ : 0 < a := by omega
  have hb₀ : b ≠ 0 := abs_pos.mp (by omega)
  induction k using (measure digitRank).wf.induction with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨0, fun _ => 0, fun _ => ⟨0, ⟨le_rfl, ha₀⟩, by simp [digit]⟩, by simp⟩
    let r := k * b % a
    have hr : r ∈ Set.Ico 0 a := ⟨Int.emod_nonneg _ ha₀.ne', Int.emod_lt_of_pos _ ha₀⟩
    have ht : a ∣ k * b - r := by
      refine ⟨k * b / a, ?_⟩
      rw [mul_comm a]
      exact sub_eq_of_eq_add (Int.ediv_mul_add_emod _ _).symm
    obtain ⟨q, hq, hlt⟩ := smaller ha hb h hne hk hr ht
    obtain ⟨n, d, hd, he⟩ := ih q hlt
    refine ⟨n + 1, Fin.cons (digit r) d, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Set.mem_image_of_mem digit hr
      | succ j => simpa using hd j
    · have hα : ((k * b : ℤ) : ℚ) = (digit r : ℚ) + ((q * b : ℤ) : ℚ) * α := by
        change k * b = digit r + a * q at hq
        rw [hq]
        push_cast
        have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb₀
        dsimp only [α]
        field_simp
      rw [Fin.sum_univ_succ, hα, he, Finset.sum_mul]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
        pow_succ, mul_assoc]

end RationalBase
