/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Prime mass in a fixed progression

For fixed reduced `b` modulo `W` and `q > 0`, a condition `n ≡ r (mod q)` inside `W n + b`
selects one class modulo `W q`. Its limiting weight follows from the log-weighted prime number
theorem in progressions. Primes in a nonunit class must divide the modulus.
-/

open Real Finset Filter
open scoped Topology

namespace MathlibExt.NumberTheory.PrimeClosure

/-- A reduced residue represented strictly between zero and the modulus. -/
@[expose] public def Reduced (W b : ℕ) : Prop := 0 < b ∧ b < W ∧ b.Coprime W

/-- The normalized log weight of the primes `W n + b`. -/
@[expose] public noncomputable def primeWeight (W b n : ℕ) : ℝ :=
  if (W * n + b).Prime then W.totient / (W : ℝ) * log (W * n + b : ℕ) else 0

/-- The ratio `φ(W)/φ(W q)` for `q > 0` if `W r + b` is a unit modulo
`q`, zero otherwise. For reduced `b` modulo `W` this tests whether
`W r + b` is coprime to `W q`. -/
@[expose] public noncomputable def residueMass (W b : ℕ) {q : ℕ} [NeZero q] (r : ZMod q) : ℝ :=
  if IsUnit ((W : ZMod q) * r + b) then W.totient / ((W * q).totient : ℝ) else 0

variable {W b q : ℕ}

/-- The prime weight is always nonnegative. -/
public theorem primeWeight_nonneg (W b n : ℕ) : 0 ≤ primeWeight W b n := by
  unfold primeWeight
  split_ifs with hp
  · exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hp.pos))
  exact le_rfl

/-- Reindex a sum over primes `W n + b` with `0 ≤ n < N` and `n ≡ r`
modulo `q > 0` as a prime sum through `W N` in a single class modulo
`W q`. Assume `0 < b < W` and `b` coprime to `W`. The summand may take
values in any additive commutative monoid. -/
public theorem sum_class {M : Type*} [AddCommMonoid M] (hb : Reduced W b)
    [NeZero q] (r : ZMod q) (N : ℕ) (f : ℕ → M) :
    (∑ n ∈ range N with ((n : ℕ) : ZMod q) = r ∧ (W * n + b).Prime, f (W * n + b)) =
    ∑ p ∈ Ioc 0 (W * N) with p.Prime ∧ p ≡ W * r.val + b [MOD W * q], f p := by
  obtain ⟨hb, hw, _⟩ := hb
  have hw₀ : 0 < W := hb.trans hw
  refine sum_bij (fun n _ => W * n + b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn, hr, hp⟩ := mem_filter.mp hn
    have he : n ≡ r.val [MOD q] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by rwa [ZMod.natCast_zmod_val])
    have ht := Nat.mul_le_mul_left W (mem_range.mp hn)
    rw [Nat.mul_succ] at ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, by omega⟩, hp, (he.mul_left' W).add_right _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hw₀ (Nat.add_right_cancel he)
  · intro p hp
    obtain ⟨hp, hpr, he⟩ := mem_filter.mp hp
    have hpb : b ≡ p [MOD W] := by
      have := he.of_dvd (dvd_mul_right W q)
      exact Nat.modulus_mul_add_modEq_iff.mp this.symm
    obtain ⟨n, hn⟩ := (Nat.modEq_iff_exists_eq_add (hpb.le_of_lt_add (by omega))).mp hpb
    rw [add_comm] at hn
    subst p
    have hn' : n ≡ r.val [MOD q] :=
      Nat.ModEq.mul_left_cancel' hw₀.ne' (he.add_right_cancel' b)
    have ht := (mem_Ioc.mp hp).2
    refine ⟨n, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left
      (by omega : W * n < W * N)), ?_, hpr⟩, rfl⟩
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hn'

/-- For a positive modulus, extend
`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop` to arbitrary residue
classes by giving the nonunit classes limiting log weight zero. -/
private theorem prime_mass [NeZero q] (a : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ Ioc 0 N with p.Prime ∧ p ≡ a [MOD q], log p) / N)
      atTop (𝓝 (if a.Coprime q then (q.totient : ℝ)⁻¹ else 0)) := by
  split_ifs with h
  · simpa [Function.comp_def] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop h).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  let T := (Ioc 0 q).filter fun p => p.Prime ∧ p ≡ a [MOD q]
  have hn : Tendsto (fun N : ℕ => (∑ p ∈ T, log p) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine hn.congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  have he : T = (Ioc 0 N).filter fun p => p.Prime ∧ p ≡ a [MOD q] := by
    ext p
    simp only [T, mem_filter, mem_Ioc]
    refine and_congr_left fun ⟨hp, he⟩ => and_congr_right fun _ => ?_
    have hdiv : p ∣ q := by
      by_contra hd
      apply h
      rw [Nat.coprime_iff_gcd_eq_one, ← he.gcd_eq]
      exact (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one
    have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdiv
    omega
  rw [he]

/-- For fixed reduced `b` modulo `W` and fixed `q > 0`, the normalized
total through `0 ≤ n < N` in each residue modulo `q` converges to
`residueMass`. -/
public theorem Reduced.mass_class (hb : Reduced W b) [NeZero q] (r : ZMod q) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N with ((n : ℕ) : ZMod q) = r,
      primeWeight W b n) / N) atTop (𝓝 (residueMass W b r)) := by
  have hw := hb.1.trans hb.2.1
  let : NeZero W := ⟨hw.ne'⟩
  let a := W * r.val + b
  have he : a.Coprime (W * q) ↔ IsUnit ((W : ZMod q) * r + b) := by
    have hu := ZMod.isUnit_iff_coprime a q
    have hf : a.Coprime W := by
      unfold a
      rw [add_comm, Nat.coprime_add_mul_left_left]
      exact hb.2.2
    rw [Nat.coprime_mul_iff_right, and_iff_right hf, ← hu]
    simp [a]
  have ht : Tendsto (fun N : ℕ => W * N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hw) tendsto_id
  have h := ((prime_mass (q := W * q) a).comp ht).const_mul (W.totient : ℝ)
  simp only [he, mul_ite, mul_zero, ← div_eq_mul_inv] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, primeWeight]
  rw [← sum_filter, filter_filter, ← mul_sum, sum_class hb r N (fun n => log n), Nat.cast_mul]
  unfold a
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The normalized prime weight in a fixed reduced progression has limiting mean one. -/
public theorem Reduced.mass (hb : Reduced W b) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, primeWeight W b n) / N) atTop (𝓝 1) := by
  have hw := hb.1.trans hb.2.1
  have ht : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  simpa [residueMass, Subsingleton.elim (_ : ZMod 1) 0, div_self ht.ne'] using
    hb.mass_class (0 : ZMod 1)

end MathlibExt.NumberTheory.PrimeClosure
