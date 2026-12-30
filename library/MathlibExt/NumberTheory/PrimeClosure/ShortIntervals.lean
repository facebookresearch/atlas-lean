/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ProgressionDrift
public import MathlibExt.NumberTheory.PrimeClosure.RoughSandwich
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
import MathlibExt.NumberTheory.PrimeClosure.TruncatedExpansion
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-!
# Sifted intervals in progressions

For `0 < A ≤ B`, a unit class modulo `1 ≤ q ≤ Y` and any real frequency, combine the
congruence on `[A,B)` with divisibility tests by the Chinese remainder theorem. Omitting the
primes dividing `q` gives the product of `1 - 1/p` over primes `p ≤ Y` divided by `φ(q)`.
There are absolute constants `a > 1` and `L > 0` in the error bound for every natural order.
-/

open Finset
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem hits_class (A B : ℕ) (ha : 0 < A) (r : ZMod q) (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime ∧ ¬p ∣ q) :
    let d := ∏ p ∈ t, p
    ∃ s : ZMod (q * d),
      hits ((Ico A B).filter fun x : ℕ => (x : ZMod q) = r) t =
        (Ico A B).filter fun x : ℕ => (x : ZMod (q * d)) = s := by
  let d := ∏ p ∈ t, p
  have hc : q.Coprime d := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((ht p hp).1.coprime_iff_not_dvd.mpr (ht p hp).2).symm
  have hf : d.primeFactors = t := Nat.primeFactors_prod fun p hp => (ht p hp).1
  let e := ZMod.chineseRemainder hc
  refine ⟨e.symm (r, 0), ?_⟩
  ext x
  simp only [hits, mem_filter, and_assoc]
  refine and_congr_right fun hx => ?_
  have hx₀ : x ≠ 0 := (ha.trans_le (mem_Ico.mp hx).1).ne'
  have he : (x : ZMod (q * d)) = e.symm (r, 0) ↔ (x : ZMod q) = r ∧ d ∣ x := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, map_natCast, Prod.ext_iff]
    exact and_congr Iff.rfl (ZMod.natCast_eq_zero_iff x d)
  rw [he]
  have h₁ := Nat.prod_primeFactors_dvd_iff (n := d) hx₀
  rw [hf] at h₁
  exact and_congr Iff.rfl h₁.symm

private theorem moment (A B : ℕ) (ha : 0 < A) (hab : A ≤ B) (r : ZMod q)
    (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ ¬p ∣ q)
    {D : ℝ} (hd : ∏ p ∈ t, (p : ℝ) ≤ D) (β : ℝ) :
    let H := hits ((Ico A B).filter fun x : ℕ => (x : ZMod q) = r) t
    ‖(∑ x ∈ H, (𝐞 (β * x) : ℂ)) -
      (weight t : ℂ) * ((∑ x ∈ Ico A B, (𝐞 (β * x) : ℂ)) / q)‖ ≤
        q * D * (2 + 2 * Real.pi * |β| * ((B - A : ℕ) : ℝ)) := by
  let d := ∏ p ∈ t, p
  have hd₀ : 0 < d := prod_pos fun p hp => (ht p hp).1.pos
  let : NeZero d := ⟨hd₀.ne'⟩
  obtain ⟨s, hs⟩ := hits_class A B ha r t ht
  have hw : weight t = (d : ℝ)⁻¹ := by simp [d, weight, prod_inv_distrib]
  have he (z : ℂ) : (weight t : ℂ) * (z / q) = z / ((q * d : ℕ) : ℂ) := by
    rw [hw]
    push_cast
    field_simp
  dsimp only
  rw [hs, he]
  refine (progression_drift A B hab s β).trans ?_
  rw [Nat.cast_mul]
  rw [← Nat.cast_prod] at hd
  gcongr

private theorem adjust (Y : ℝ) (hq : (q : ℝ) ≤ Y) :
    (∏ p ∈ ⌊Y⌋₊.primesLE \ q.primeFactors, (1 - (p : ℝ)⁻¹)) / q =
      (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) / q.totient := by
  have hq₀ := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht := Nat.totient_pos.mpr hq₀
  have h₁ : q.primeFactors ⊆ ⌊Y⌋₊.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (Nat.le_floor hq),
      Nat.prime_of_mem_primeFactors hp⟩
  have he : (q.totient : ℝ) = q * (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by
    simpa [one_div] using
      MathlibExt.NumberTheory.DuffinSchaeffer.cast_totient_eq_mul_prod q
  rw [div_eq_div_iff (by positivity) (by positivity), he, mul_left_comm,
    prod_sdiff h₁, mul_comm]

omit [NeZero q] in
private theorem omit_factors (X S : Finset ℕ) (r : ZMod q) (hr : IsUnit r) :
    sift (X.filter fun x : ℕ => (x : ZMod q) = r) (S \ q.primeFactors) =
      (sift X S).filter fun x : ℕ => (x : ZMod q) = r := by
  ext x
  simp only [sift, mem_filter]
  by_cases hx : (x : ZMod q) = r
  · have hc := (ZMod.isUnit_iff_coprime x q).mp (hx.symm ▸ hr)
    have he : (S \ q.primeFactors) ∩ x.primeFactors = S ∩ x.primeFactors := by
      ext p
      have h : p ∈ x.primeFactors → p ∉ q.primeFactors :=
        fun hp => disjoint_left.mp hc.disjoint_primeFactors hp
      simp only [mem_inter, mem_sdiff]
      tauto
    simp [hx, he]
  · simp [hx]


/-- There exist absolute constants `a > 1` and `L > 0` for the following estimate at every
natural order `k`. Let `0 < A ≤ B`, `1 ≤ q ≤ Y`, and let `r` be a unit modulo `q`. For any
real frequency `β`, the Fourier sum on `[A,B)` restricted to class `r` and sifted by all
primes through `Y` has main term the full interval sum times `V`, where `V` is the product of
`1 - 1/p` over primes `p ≤ Y` divided by `φ(q)`. -/
public theorem sifted_progression :
    ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ {q : ℕ} [NeZero q] (A B : ℕ), 0 < A → A ≤ B →
    ∀ (r : ZMod q), IsUnit r → ∀ (β Y : ℝ), (q : ℝ) ≤ Y → ∀ k : ℕ,
      let V := (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) / q.totient
      ‖(∑ x ∈ sift (Ico A B) ⌊Y⌋₊.primesLE with ((x : ℕ) : ZMod q) = r,
          (𝐞 (β * x) : ℂ)) - (V : ℂ) * ∑ x ∈ Ico A B, (𝐞 (β * x) : ℂ)‖ ≤
        L / a ^ k * V * ((B - A : ℕ) : ℝ) +
          q * (Y ^ (2 * k + 4)) ^ 2 * (2 + 2 * Real.pi * |β| * ((B - A : ℕ) : ℝ)) := by
  obtain ⟨a, L, ha, hl, h⟩ := weighted_sieve
  refine ⟨a, L, ha, hl, ?_⟩
  intro q _ A B hA hab r hr β Y hq k
  let S := ⌊Y⌋₊.primesLE \ q.primeFactors
  let X := (Ico A B).filter fun x : ℕ => (x : ZMod q) = r
  let Z := ∑ x ∈ Ico A B, (𝐞 (β * x) : ℂ)
  let H : ℝ := ((B - A : ℕ) : ℝ)
  let D := Y ^ (2 * k + 4)
  let E := q * D * (2 + 2 * Real.pi * |β| * H)
  have hq₀ := Nat.pos_of_ne_zero (NeZero.ne q)
  have hy : 1 ≤ Y := le_trans (by exact_mod_cast hq₀) hq
  have hy₀ : 0 < Y := by linarith
  have hs (p) (hp : p ∈ S) : p.Prime ∧ (p : ℝ) ≤ Y := by
    obtain ⟨h₁, h₂⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact ⟨h₂, (Nat.cast_le.mpr h₁).trans (Nat.floor_le hy₀.le)⟩
  have hz : ‖Z / q‖ ≤ H / q := by
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa [H, Nat.card_Ico] using norm_sum_le (Ico A B) (fun x => (𝐞 (β * x) : ℂ))
  have hm : ∀ t ⊆ S, (∏ p ∈ t, (p : ℝ)) ≤ D →
      ‖(∑ x ∈ hits X t, (𝐞 (β * x) : ℂ)) - (weight t : ℂ) * (Z / q)‖ ≤ E ∧
      |((hits X t).card : ℝ) - weight t * (H / q)| ≤ E := by
    intro t ht hd
    have hp (p) (hpt : p ∈ t) : p.Prime ∧ ¬p ∣ q := by
      have hpr := (hs p (ht hpt)).1
      exact ⟨hpr, fun hdiv => (mem_sdiff.mp (ht hpt)).2 (hpr.mem_primeFactors' hdiv)⟩
    refine ⟨moment A B hA hab r t hp hd β, ?_⟩
    have h₀ : |((hits X t).card : ℝ) - weight t * (H / q)| ≤ q * D * 2 := by
      simpa [X, H, Nat.card_Ico, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Real.norm_eq_abs] using
        moment A B hA hab r t hp hd 0
    exact h₀.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold H; positivity))
      (by unfold D; positivity))
  have hh := h X S (fun x => (𝐞 (β * x) : ℂ)) (Z / q) k hy hs
    (by unfold E H D; positivity : 0 ≤ E) hz (by simp) hm
  change ‖(∑ x ∈ sift X S, (𝐞 (β * x) : ℂ)) -
    Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * (Z / q)‖ ≤ _ at hh
  have he := adjust Y hq
  change (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) / q = _ at he
  have hX : sift X S = _ := omit_factors (Ico A B) ⌊Y⌋₊.primesLE r hr
  rw [hX] at hh
  dsimp only
  rw [← he, Complex.ofReal_div, Complex.ofReal_natCast]
  convert hh using 2
  · unfold Z
    ring
  · unfold H
    ring
  · unfold E H D
    ring

end MathlibExt.NumberTheory.PrimeClosure
