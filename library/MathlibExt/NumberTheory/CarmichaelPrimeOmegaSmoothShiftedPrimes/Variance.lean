/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import MathlibExt.NumberTheory.PrimeCounting.ArithmeticLargeSieve
import MathlibExt.Analysis.Fourier.ZModAddCharSum
import Mathlib.Tactic

/-!
# Residue class variance over prime moduli

Centering removes exactly the zero frequency. The remaining frequencies have reduced
prime denominators, so that the additive large sieve applies to all of them at once.
-/

open Finset MathlibExt.NumberTheory.PrimeCounting
open scoped ComplexConjugate

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

/-- Sum of `c n` over `1 ≤ n ≤ M` in the residue class `r` modulo `p`. -/
@[expose] public def mass (p M : ℕ) (c : ℕ → ℝ) (r : ZMod p) : ℝ :=
  ∑ n ∈ (Ioc 0 M).filter (fun n : ℕ ↦ (n : ZMod p) = r), c n

/-- Corollary of `Finset.sum_fiberwise`: for `p ≠ 0`, summing the masses over all residues
modulo `p` gives the total weight of `c` on `1 ≤ n ≤ M`. -/
public lemma sum_mass (p M : ℕ) [NeZero p] (c : ℕ → ℝ) :
    ∑ r, mass p M c r = ∑ n ∈ Ioc 0 M, c n :=
  sum_fiberwise _ (fun n : ℕ ↦ (n : ZMod p)) c

/-- Sum over all residues modulo `p` of the squared differences between their masses on
`1,…,M` and the total mass divided by `p`. The value at modulus zero is defined to be zero. -/
@[expose] public def variance (p M : ℕ) (c : ℕ → ℝ) : ℝ :=
  if hp : p = 0 then 0 else
    let : NeZero p := ⟨hp⟩
    ∑ r : ZMod p, (mass p M c r - (∑ n ∈ Ioc 0 M, c n) / p) ^ 2

/-- For `p ≠ 0`, the variance of real weights `c` on `1,…,M` is the sum over all residues
modulo `p` of the squared deviations of their masses from the total weight divided by `p`. -/
public lemma variance_eq (p M : ℕ) [NeZero p] (c : ℕ → ℝ) :
    variance p M c = ∑ r : ZMod p, (mass p M c r - (∑ n ∈ Ioc 0 M, c n) / p) ^ 2 := by
  rw [variance, dite_eq_right (NeZero.ne p)]

private def transform {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (k : ZMod p) : ℂ :=
  ∑ r, (f r : ℂ) * ZMod.stdAddChar (r * k)

private lemma parseval {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    ∑ k, ‖transform f k‖ ^ 2 = (p : ℝ) * ∑ r, f r ^ 2 := by
  have ortho (r s : ZMod p) : (∑ k, ZMod.stdAddChar ((r - s) * k)) =
      if r = s then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
  apply Complex.ofReal_injective
  simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self]
  have term (k r s : ZMod p) :
      conj ((f r : ℂ) * ZMod.stdAddChar (r * k)) * (f s * ZMod.stdAddChar (s * k)) =
      (f r * f s : ℂ) * ZMod.stdAddChar ((s - r) * k) := by
    rw [sub_mul, ← MetaMathlibExt.stdAddChar_mul_star, map_mul, Complex.conj_ofReal]
    change _ = _ * (_ * conj _)
    ring
  simp only [transform, map_sum, sum_mul, mul_sum, term]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum, ortho]
  simp [mul_ite, sq, mul_comm]

private lemma variance_fourier (p M : ℕ) [NeZero p] (c : ℕ → ℝ) :
    (p : ℝ) * variance p M c =
      ∑ k : {k : ZMod p // k ≠ 0}, ‖transform (mass p M c) k.val‖ ^ 2 := by
  have h0 : transform (mass p M c) 0 = ((∑ n ∈ Ioc 0 M, c n : ℝ) : ℂ) := by
    simp [transform, ← Complex.ofReal_sum, sum_mass]
  have hs := sum_erase_add univ (fun k ↦ ‖transform (mass p M c) k‖ ^ 2) (mem_univ 0)
  have he := sum_subtype (F := inferInstance) (univ.erase (0 : ZMod p))
    (p := fun k ↦ k ≠ 0) (by simp) (fun k ↦ ‖transform (mass p M c) k‖ ^ 2)
  rw [he, h0, Complex.norm_real, Real.norm_eq_abs, sq_abs, parseval] at hs
  rw [variance_eq]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_mass,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [eq_sub_of_add_eq hs]
  field_simp
  ring

private lemma phase (p : ℕ) [NeZero p] (k : ZMod p) (n : ℕ) :
    Complex.exp (((2 * Real.pi * (n * ((k.val : ℝ) / p)) : ℝ) : ℂ) * Complex.I) =
      ZMod.stdAddChar ((n : ZMod p) * k) := by
  have h := ZMod.stdAddChar_coe (N := p) ((n : ℤ) * k.val)
  push_cast at h ⊢
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  ring

private lemma expansion (p M : ℕ) [NeZero p] (k : ZMod p) (c : ℕ → ℝ) :
    (∑ n ∈ range (M + 1), (if n = 0 then 0 else (c n : ℂ)) *
      Complex.exp (((2 * Real.pi * (n * ((k.val : ℝ) / p)) : ℝ) : ℂ) * Complex.I)) =
      transform (mass p M c) k := by
  simp_rw [phase]
  rw [show range (M + 1) = Icc 0 M by ext; simp,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le M), ite_eq_left rfl, zero_mul, zero_add]
  rw [← sum_fiberwise _ (fun n : ℕ ↦ (n : ZMod p))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mass, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn, hr⟩ := mem_filter.mp hn
  rw [ite_eq_right (mem_Ioc.mp hn).1.ne', hr]

private lemma cross_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {k : ZMod p} {l : ZMod q} (hk : k ≠ 0) (hl : l ≠ 0)
    (hne : ¬(p = q ∧ k.val = l.val)) : k.val * q ≠ l.val * p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  intro h
  have h₁ := Nat.coprime_of_lt_prime ((ZMod.val_ne_zero k).mpr hk) k.val_lt hp
  have h₂ := Nat.coprime_of_lt_prime ((ZMod.val_ne_zero l).mpr hl) l.val_lt hq
  have e := Nat.dvd_antisymm
    (h₁.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _ : p ∣ k.val * q))
    (h₂.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _ : q ∣ l.val * p))
  subst q
  exact hne ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos h⟩

/-- For primes `S` in `[P,Q]` with `P > 0`, `Q ≥ 1`, and `M ≤ Q²`, the sum over `p ∈ S`
of the residue variances of the real coefficients `c` on `1,…,M` is bounded by `4 Q² / P`
times the sum of squares of the coefficients. -/
public lemma variance_le (S : Finset ℕ) (P Q : ℝ) (M : ℕ) (c : ℕ → ℝ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q)
    (hP : 0 < P) (hQ : 1 ≤ Q) (hM : (M : ℝ) ≤ Q ^ 2) :
    ∑ p ∈ S, variance p M c ≤ 4 * Q ^ 2 / P * ∑ n ∈ Ioc 0 M, c n ^ 2 := by
  classical
  let : ∀ p : S, NeZero p.val := fun p ↦ ⟨(hS _ p.property).1.ne_zero⟩
  let J := (p : S) × {k : ZMod p.val // k ≠ 0}
  let x : J → ℝ := fun j ↦ (j.2.val.val : ℝ) / j.1.val
  have hq : 0 < Q := by linarith
  have sep (i j : J) (hne : i ≠ j) :
      1 / Q ^ 2 ≤ ‖((x i - x j : ℝ) : AddCircle (1 : ℝ))‖ := by
    obtain ⟨p, k⟩ := i
    obtain ⟨q, l⟩ := j
    obtain ⟨hp, _, hpQ⟩ := hS _ p.property
    obtain ⟨hq', _, hqQ⟩ := hS _ q.property
    have hsz := Nat.le_floor hqQ
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hz : (0 : ℝ) < ⌊Q⌋₊ := by exact_mod_cast hq'.pos.trans_le hsz
    refine le_trans (one_div_le_one_div_of_le (mul_pos hpos hz) ?_)
      (btFareySpacing _ _ _ _ _ hp.pos hq'.pos k.val.val_lt l.val.val_lt hsz
        (cross_ne hp hq' k.property l.property ?_))
    · rw [sq]; exact mul_le_mul hpQ (Nat.floor_le hq.le) hz.le hq.le
    · rintro ⟨he, hv⟩
      have : p = q := Subtype.ext he
      subst q
      exact hne (by rw [show k = l from Subtype.ext (ZMod.val_injective _ hv)])
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else c n
  have h := weightedLargeSieve (M + 1) x (fun _ ↦ 1 / Q ^ 2) a (by intros; positivity) sep
  have ha : ∑ n ∈ range (M + 1), ‖a n‖ ^ 2 = ∑ n ∈ Ioc 0 M, c n ^ 2 := by
    rw [show range (M + 1) = Icc 0 M by ext; simp,
      ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le M), show a 0 = 0 by simp [a], norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
    exact sum_congr rfl fun n hn ↦ by
      simp [a, (mem_Ioc.mp hn).1.ne', Real.norm_eq_abs, sq_abs]
  rw [ha, ← mul_sum, inv_mul_le_iff₀ (by positivity), Fintype.sum_sigma] at h
  have hv (p : S) : 0 ≤ variance p.val M c := by rw [variance_eq]; positivity
  have he := sum_subtype (F := inferInstance) S (p := fun p ↦ p ∈ S) (by simp)
    (fun p ↦ P * variance p M c)
  rw [div_mul_eq_mul_div, le_div_iff₀ hP, mul_comm, mul_sum, he]
  refine (sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_right
    (hS _ p.property).2.1 (hv p))).trans ?_
  simp_rw [variance_fourier]
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · exact sum_congr rfl fun p _ ↦ sum_congr rfl fun k _ ↦ by rw [expansion]
  · push_cast
    rw [show 3 / (2 * (1 / Q ^ 2)) = 3 * Q ^ 2 / 2 by field_simp]
    nlinarith

end

end MetaMathlibExt.SmoothShiftedPrimes
