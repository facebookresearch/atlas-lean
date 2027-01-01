/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import MathlibExt.NumberTheory.ModularInverseProductMean
public import MathlibExt.NumberTheory.ModularInverseProductMeanCoprimeSumMulAdditiveCharacter
public import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
public import MathlibExt.NumberTheory.ModularInverseProductMeanWeightedRootDistance
public import MathlibExt.NumberTheory.DivisorGCDSum
public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.DivisorCountBound
import MathlibExt.NumberTheory.RamanujanSum.Identities
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence

/-!
# Fourth moment of weighted odd character sums

The proof of `MetaMathlibExt.odd_character_weighted_sum_fourth_moment` groups the additive
Fourier expansion into blocks. The conductor gives a uniform bound within each block,
and Ramanujan sums control the second moments across characters.
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset

section Helpers

/-- Parseval's identity for functions on the units modulo `n` and the Dirichlet characters. -/
lemma character_parseval {n : ℕ} [NeZero n] (f : (ZMod n)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, ‖∑ u : (ZMod n)ˣ, f u * χ u‖ ^ 2 =
      (n.totient : ℝ) * ∑ u : (ZMod n)ˣ, ‖f u‖ ^ 2 := by
  classical
  have horth (u v : (ZMod n)ˣ) :
      ∑ χ : DirichletCharacter ℂ n, χ u * (starRingEnd ℂ) (χ v) =
        if u = v then (n.totient : ℂ) else 0 := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod n)
    simp only [Units.val_inj, eq_comm (a := v)] at h
    rw [← h]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_comm, starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit]
  apply ofReal_injective
  simp only [ofReal_sum, ofReal_mul, ofReal_natCast, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum, mul_mul_mul_comm (f _)]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact mul_comm _ _

private lemma zmod_sum_natCast {n : ℕ} [NeZero n] (F : ZMod n → ℂ) :
    ∑ a : ZMod n, F a = ∑ a ∈ range n, F (a : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range (fun a => F (a : ZMod (n + 1)))]
    exact sum_congr rfl fun a _ => congrArg F (Fin.cast_val_eq_self a).symm

private noncomputable def phase (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (k : ℂ) / n)

private lemma phase_eq_stdAddChar (n k : ℕ) [NeZero n] :
    phase n k = ZMod.stdAddChar (k : ZMod n) := by
  simpa only [phase, Int.cast_natCast] using (ZMod.stdAddChar_coe (N := n) (k : ℤ)).symm

private lemma phase_add (n a b : ℕ) : phase n (a + b) = phase n a * phase n b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_mul_cancel (n d a : ℕ) (hd : d ≠ 0) :
    phase (n * d) (a * d) = phase n a := by
  unfold phase
  push_cast
  congr 1
  rw [← mul_assoc (2 * (Real.pi : ℂ) * I), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd)]

private lemma sum_phase (n k : ℕ) [NeZero n] :
    ∑ j ∈ range n, phase n (j * k) = if n ∣ k then (n : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (k : ZMod n) (ZMod.isPrimitive_stdAddChar n)
  rw [zmod_sum_natCast] at h
  simpa only [phase_eq_stdAddChar, Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.card,
    Nat.cast_ite, Nat.cast_zero] using h

private noncomputable def charGauss {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (k : ℕ) : ℂ :=
  gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod n))

private lemma charGauss_eq_sum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (k : ℕ) :
    charGauss χ k = ∑ a ∈ range n, χ (a : ZMod n) * phase n (a * k) := by
  unfold charGauss gaussSum
  rw [zmod_sum_natCast]
  simp only [phase_eq_stdAddChar, Nat.cast_mul, AddChar.mulShift_apply, mul_comm (k : ZMod n)]

private lemma sum_over_periods (f h : ℕ) (hh : h ≠ 0) (ψ : DirichletCharacter ℂ f)
    (k : ℕ) :
    ∑ b ∈ range (f * h), ψ (b : ZMod f) * phase (f * h) (b * k) =
      (∑ a ∈ range f, ψ (a : ZMod f) * phase (f * h) (a * k)) *
        (if h ∣ k then (h : ℂ) else 0) := by
  let : NeZero h := ⟨hh⟩
  have hblocks (F : ℕ → ℂ) (m : ℕ) :
      ∑ b ∈ range (f * m), F b = ∑ j ∈ range m, ∑ a ∈ range f, F (f * j + a) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
  rw [hblocks, ← sum_phase, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have hf : f ≠ 0 := (Nat.zero_le a).trans_lt (mem_range.mp ha) |>.ne'
  rw [add_mul, phase_add, show f * j * k = j * k * f by ac_rfl, Nat.mul_comm f h,
    phase_mul_cancel h f _ hf]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  ring

private lemma div_sieve (g : ℕ) (hg : g ≠ 0) (a : ℕ) :
    (∑ d ∈ g.divisors with d ∣ a, (ArithmeticFunction.moebius d : ℂ)) =
      if a.Coprime g then 1 else 0 := by
  have hsets : g.divisors.filter (fun d => d ∣ a) = (a.gcd g).divisors := by
    ext d
    simp [Nat.mem_divisors, hg, Nat.gcd_ne_zero_right hg, Nat.dvd_gcd_iff, and_comm]
  rw [hsets]
  change (∑ d ∈ (a.gcd g).divisors, (↑ArithmeticFunction.moebius : ArithmeticFunction ℂ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private lemma sum_divisible_range (n d : ℕ) (hd : d ∣ n) (hd0 : 0 < d)
    (F : ℕ → ℂ) :
    (∑ a ∈ range n with d ∣ a, F a) = ∑ b ∈ range (n / d), F (d * b) := by
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m hd0,
    ← sum_image (f := F) fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hd0]
  refine sum_congr (ext fun a => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨ha, b, rfl⟩
    exact ⟨b, Nat.lt_of_mul_lt_mul_left ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hb hd0, dvd_mul_right _ _⟩

private lemma conductor_sieve {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (k : ℕ) :
    charGauss χ k =
      ∑ d ∈ (n / χ.conductor).divisors, (ArithmeticFunction.moebius d : ℂ) *
        (∑ a ∈ range n with d ∣ a, χ.primitiveCharacter (a : ZMod χ.conductor) *
          phase n (a * k)) := by
  classical
  let f := χ.conductor
  let g := n / f
  have hn : f * g = n := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hg : g ≠ 0 := right_ne_zero_of_mul (hn ▸ NeZero.ne n)
  have hpointwise (a : ℕ) :
      χ (a : ZMod n) =
        (∑ d ∈ g.divisors with d ∣ a, (ArithmeticFunction.moebius d : ℂ)) *
          χ.primitiveCharacter (a : ZMod f) := by
    rw [div_sieve g hg]
    by_cases h : a.Coprime g
    · rw [ite_eq_left h, one_mul]
      by_cases hf : a.Coprime f
      · have hcp : a.Coprime n := hn ▸ (Nat.coprime_mul_iff_right.mpr ⟨hf, h⟩)
        have hcast := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcp)
        simpa only [Int.cast_natCast] using hcast.symm
      · have hnf : ¬a.Coprime n := fun hcp =>
          hf (hcp.of_dvd_right χ.conductor_dvd_level)
        rw [MulChar.map_nonunit χ (fun hu => hnf ((ZMod.isUnit_iff_coprime a n).mp hu)),
          MulChar.map_nonunit _ (fun hu => hf ((ZMod.isUnit_iff_coprime a f).mp hu))]
    · have hnc : ¬a.Coprime n := fun hcp =>
        h (hcp.of_dvd_right (hn ▸ dvd_mul_left g f))
      rw [ite_eq_right h, zero_mul,
        MulChar.map_nonunit χ (fun hu => hnc ((ZMod.isUnit_iff_coprime a n).mp hu))]
  rw [charGauss_eq_sum]
  simp_rw [hpointwise, mul_assoc, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

private lemma sieved_gauss_le {n f g d k : ℕ} (hn : f * g = n) (hd : d ∣ g) (hd0 : 0 < d)
    [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive) :
    ‖∑ a ∈ range n with d ∣ a, ψ (a : ZMod f) * phase n (a * k)‖ ≤
      if g / d ∣ k then (g / d : ℕ) * Real.sqrt f else 0 := by
  have hcofactor := Nat.mul_div_cancel' hd
  have hdvd : d ∣ n := hn ▸ dvd_mul_of_dvd_right hd f
  rw [sum_divisible_range n d hdvd hd0]
  let h := g / d
  have hnd : (f * h) * d = n := by
    rw [show f * h * d = f * (d * h) by ac_rfl, hcofactor, hn]
  have hn' : n / d = f * h := by rw [← hnd, Nat.mul_div_cancel _ hd0]
  have hp (b : ℕ) : phase n (d * b * k) = phase (f * h) (b * k) := by
    rw [← hnd, show d * b * k = (b * k) * d by ac_rfl, phase_mul_cancel _ _ _ hd0.ne']
  simp only [Nat.cast_mul, map_mul, hp]
  simp_rw [mul_assoc (ψ (d : ZMod f)), ← mul_sum]
  change ‖ψ (d : ZMod f) * (∑ b ∈ range (n / d), ψ (b : ZMod f) * phase (f * h) (b * k))‖ ≤ _
  rw [hn', norm_mul]
  by_cases hh : h = 0
  · simp [h, hh]
  rw [sum_over_periods f h hh ψ k]
  change _ ≤ if h ∣ k then (h : ℝ) * Real.sqrt f else 0
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := hk
    have he (a : ℕ) : phase (f * h) (a * (h * j)) = phase f (a * j) := by
      rw [show a * (h * j) = a * j * h by ac_rfl, phase_mul_cancel _ _ _ hh]
    simp only [he, ← charGauss_eq_sum, charGauss, gaussSum_mulShift_of_isPrimitive _ hψ, norm_mul,
      DirichletCharacter.norm_gaussSum_stdAddChar hψ, norm_natCast]
    calc
      _ ≤ 1 * (1 * Real.sqrt f * h) := by
        gcongr <;> exact DirichletCharacter.norm_le_one _ _
      _ = _ := by ring
  · simp

private lemma sum_multiples_weight_le (h K : ℕ) :
    (∑ k ∈ Icc 1 K, if h ∣ k then (h : ℝ) else 0) ≤ K := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, show Icc 1 K = Ioc 0 K from
    Icc_add_one_left_eq_Ioc 0 K, Nat.Ioc_filter_dvd_card_eq_div]
  exact_mod_cast Nat.div_mul_le_self K h

private lemma gauss_prefix_bound {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (K : ℕ) :
    ∑ k ∈ Icc 1 K, ‖charGauss χ k‖ ≤ 2 * (K : ℝ) * Real.sqrt n := by
  classical
  let f := χ.conductor
  let g := n / f
  let : NeZero f := ⟨χ.conductor_ne_zero⟩
  have hn : f * g = n := Nat.mul_div_cancel' χ.conductor_dvd_level
  calc
    _ ≤ ∑ k ∈ Icc 1 K, ∑ d ∈ g.divisors,
          if g / d ∣ k then (g / d : ℕ) * Real.sqrt f else 0 := by
      refine sum_le_sum fun k _ => ?_
      rw [conductor_sieve]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, norm_intCast]
      have hm : (|(ArithmeticFunction.moebius d)| : ℝ) ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc
        _ ≤ 1 * ‖∑ a ∈ range n with d ∣ a,
            χ.primitiveCharacter (a : ZMod f) * phase n (a * k)‖ :=
          mul_le_mul_of_nonneg_right hm (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact sieved_gauss_le hn (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd)
            _ χ.primitiveCharacter_isPrimitive
    _ ≤ ∑ _ ∈ g.divisors, (K : ℝ) * Real.sqrt f := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      simpa only [ite_mul, zero_mul, sum_mul] using
        mul_le_mul_of_nonneg_right (sum_multiples_weight_le (g / d) K) (Real.sqrt_nonneg f)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hs : Real.sqrt n = Real.sqrt f * Real.sqrt g := by
        rw [← Real.sqrt_mul (by positivity), ← Nat.cast_mul, hn]
      rw [hs]
      calc
        _ ≤ (2 * Real.sqrt g) * ((K : ℝ) * Real.sqrt f) :=
          mul_le_mul_of_nonneg_right (card_divisors_le_two_mul_sqrt g) (by positivity)
        _ = _ := by ring

private lemma charGauss_eq_units {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (k : ℕ) :
    charGauss χ k = ∑ u : (ZMod n)ˣ, χ u * ZMod.stdAddChar ((u : ZMod n) * (k : ZMod n)) := by
  classical
  unfold charGauss gaussSum
  simp only [AddChar.mulShift_apply, mul_comm (k : ZMod n)]
  refine (Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun a ha => ?_)
    fun _ => rfl).symm
  rw [MulChar.map_nonunit _ fun ⟨u, hu⟩ => ha ⟨u, hu⟩, zero_mul]

private lemma gauss_block_second_moment {n : ℕ} [NeZero n] (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, ‖∑ k ∈ s, w k * charGauss χ k‖ ^ 2) ≤
      (n.totient : ℝ) * ∑ k ∈ s, ∑ l ∈ s,
        (‖w k‖ * ‖w l‖) * ‖ramanujanSum n ((k : ℤ) - l)‖ := by
  let F (u : (ZMod n)ˣ) := ∑ k ∈ s, w k * ZMod.stdAddChar ((u : ZMod n) * (k : ZMod n))
  have ht (χ : DirichletCharacter ℂ n) :
      (∑ k ∈ s, w k * charGauss χ k) = ∑ u : (ZMod n)ˣ, F u * χ u := by
    simp only [charGauss_eq_units, F, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
    ring
  simp_rw [ht, character_parseval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hexpand :
      (∑ u : (ZMod n)ˣ, (‖F u‖ : ℂ) ^ 2) =
        ∑ k ∈ s, ∑ l ∈ s, (w k * (starRingEnd ℂ) (w l)) * ramanujanSum n ((k : ℤ) - l) := by
    have hu (u : (ZMod n)ˣ) :
        (‖F u‖ : ℂ) ^ 2 = ∑ k ∈ s, ∑ l ∈ s, (w k * (starRingEnd ℂ) (w l)) *
          ZMod.stdAddChar ((u : ZMod n) * (((k : ℤ) - l : ℤ) : ZMod n)) := by
      rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [F, map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [map_mul, Int.cast_sub, Int.cast_natCast, mul_sub]
      change w k * ZMod.stdAddChar ((u : ZMod n) * (k : ZMod n)) *
        ((starRingEnd ℂ) (w l) *
          (starRingEnd ℂ) (ZMod.stdAddChar ((u : ZMod n) * (l : ZMod n)))) = _
      rw [← AddChar.map_neg_eq_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hu]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [ramanujanSum, mul_sum]
  have hnonneg : 0 ≤ ∑ u : (ZMod n)ˣ, ‖F u‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖(∑ u : (ZMod n)ˣ, (‖F u‖ : ℂ) ^ 2)‖ := by
      simp_rw [← ofReal_pow]
      rw [← ofReal_sum, norm_real, Real.norm_of_nonneg hnonneg]
    _ = _ := congrArg Norm.norm hexpand
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun l _ => by rw [norm_mul, norm_mul, Complex.norm_conj]))

private lemma sum_gcd_bound (n M : ℕ) [NeZero n] :
    (∑ k ∈ Icc 1 M, (Nat.gcd n k : ℝ)) ≤ M * n.divisors.card := by
  calc
    _ ≤ ∑ k ∈ Icc 1 M, ∑ d ∈ n.divisors, if d ∣ k then (d : ℝ) else 0 := by
      refine sum_le_sum fun k _ => ?_
      have hd : Nat.gcd n k ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, NeZero.ne n⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right n k)] using
        single_le_sum (f := fun d => if d ∣ k then (d : ℝ) else 0)
          (fun d _ => by positivity) hd
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using
        sum_le_sum (s := n.divisors) (fun d _ => sum_multiples_weight_le d M)

/-- If `g` is injective on `s` with values in `[1, M]`, then for `n ≠ 0` the sum of
`gcd (n, g l)` over `l ∈ s` is at most `M` times the number of divisors of `n`. -/
private lemma sum_gcd_comp_bound {n M : ℕ} [NeZero n] {s : Finset ℕ} {g : ℕ → ℕ}
    (hg : Set.InjOn g s) (hM : ∀ l ∈ s, g l ∈ Icc 1 M) :
    (∑ l ∈ s, (Nat.gcd n (g l) : ℝ)) ≤ M * n.divisors.card := by
  rw [← sum_image (f := fun a => (Nat.gcd n a : ℝ)) hg]
  exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hM)
    fun _ _ _ => by positivity).trans (sum_gcd_bound n M)

private lemma gcd_shift_sum_bound {s : Finset ℕ} {M : ℕ} (hs : s ⊆ Icc 1 M)
    {k : ℕ} (hk : k ∈ s) (n : ℕ) [NeZero n] :
    (∑ l ∈ s, ‖ramanujanSum n ((k : ℤ) - l)‖) ≤ n.totient + 2 * M * n.divisors.card := by
  classical
  have hsplit (l : ℕ) :
      ‖ramanujanSum n ((k : ℤ) - l)‖ ≤
        (if l = k then (n.totient : ℝ) else 0) +
        (if k < l then (Nat.gcd n (l - k) : ℝ) else 0) +
        (if l < k then (Nat.gcd n (k - l) : ℝ) else 0) := by
    rcases lt_trichotomy l k with h | rfl | h
    · have he : ((k : ℤ) - l) = ((k - l : ℕ) : ℤ) := by omega
      simpa [h, h.ne, h.not_gt, he, Int.gcd_def, Nat.gcd_comm] using
        (norm_ramanujanSum_le_gcd (n := n) (↑(k - l : ℕ) : ℤ))
    · simp
    · have he : ((k : ℤ) - l) = -((l - k : ℕ) : ℤ) := by omega
      simpa [h, h.ne', h.not_gt, he, Int.gcd_def, Nat.gcd_comm] using
        (norm_ramanujanSum_le_gcd (n := n) (-↑(l - k : ℕ) : ℤ))
  have hrange (l : ℕ) (hl : l ∈ s) : 1 ≤ l ∧ l ≤ M := mem_Icc.mp (hs hl)
  have hforward :
      (∑ l ∈ s with k < l, (Nat.gcd n (l - k) : ℝ)) ≤ M * n.divisors.card := by
    refine sum_gcd_comp_bound (fun a ha b hb hab => ?_) fun l hl => mem_Icc.mpr ?_
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · obtain ⟨hl, hkl⟩ := mem_filter.mp hl
      have := hrange l hl
      omega
  have hbackward :
      (∑ l ∈ s with l < k, (Nat.gcd n (k - l) : ℝ)) ≤ M * n.divisors.card := by
    refine sum_gcd_comp_bound (fun a ha b hb hab => ?_) fun l hl => mem_Icc.mpr ?_
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp hl).2
      have := hrange k hk
      omega
  refine (sum_le_sum fun l _ => hsplit l).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hk, ← sum_filter, ← sum_filter]
  linarith

private lemma gauss_block_fourth_moment {n : ℕ} [NeZero n] {K R : ℕ} (hK : 0 < K)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 (R * K)) (w : ℕ → ℂ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ (n : ℝ) / K) :
    (∑ χ : DirichletCharacter ℂ n, ‖∑ k ∈ s, w k * charGauss χ k‖ ^ 4) ≤
      4 * (R : ℝ) ^ 3 * (n : ℝ) ^ 5 * n.totient *
        ((n.totient : ℝ) / K + 2 * R * n.divisors.card) := by
  let A := 2 * (R : ℝ) * (n : ℝ) * Real.sqrt n
  have hsup (χ : DirichletCharacter ℂ n) : ‖∑ k ∈ s, w k * charGauss χ k‖ ≤ A := by
    calc
      _ ≤ ∑ k ∈ s, ‖w k‖ * ‖charGauss χ k‖ := by
        simpa only [norm_mul] using norm_sum_le s (fun k => w k * charGauss χ k)
      _ ≤ ∑ k ∈ s, ((n : ℝ) / K) * ‖charGauss χ k‖ :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hw k hk) (norm_nonneg _)
      _ ≤ ((n : ℝ) / K) * (2 * (R * K : ℕ) * Real.sqrt n) := by
        rw [← mul_sum]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _).trans
          (gauss_prefix_bound χ (R * K))
      _ = A := by
        push_cast
        unfold A
        field_simp
  have hcard : (s.card : ℝ) ≤ (R * K : ℕ) := by
    have hc := card_le_card hs
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ n, A ^ 2 * ‖∑ k ∈ s, w k * charGauss χ k‖ ^ 2 := by
      refine sum_le_sum fun χ _ => ?_
      rw [pow_succ, pow_succ, pow_succ, pow_one]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hsup χ) 2
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖∑ k ∈ s, w k * charGauss χ k‖)]
    _ ≤ A ^ 2 * ((n.totient : ℝ) *
        ((R * K : ℕ) * ((n : ℝ) / K) ^ 2 * (n.totient + 2 * (R * K : ℕ) * n.divisors.card))) := by
      rw [← mul_sum]
      gcongr
      refine (gauss_block_second_moment s w).trans ?_
      gcongr
      calc
        _ ≤ ∑ k ∈ s, (((n : ℝ) / K) ^ 2 *
            (n.totient + 2 * (R * K : ℕ) * n.divisors.card)) := by
          refine sum_le_sum fun k hk => ?_
          calc
            _ ≤ ∑ l ∈ s, ((n : ℝ) / K) ^ 2 * ‖ramanujanSum n ((k : ℤ) - l)‖ := by
              refine sum_le_sum fun l hl => ?_
              rw [pow_two]
              gcongr <;> exact hw _ (by assumption)
            _ ≤ _ := by
              rw [← mul_sum]
              gcongr
              exact gcd_shift_sum_bound hs hk n
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          gcongr
    _ = _ := by
      unfold A
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
      ring

private noncomputable def linearFourierWeight (n : ℕ) [NeZero n] (k : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ZMod.dft (fun a : ZMod n => (a.val : ℂ)) (k : ZMod n)

private lemma linearFourierWeight_eq {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k)
    (hkn : k < n) :
    linearFourierWeight n k = - (1 - exp (2 * Real.pi * I * (-(k : ℂ)) / n))⁻¹ := by
  unfold linearFourierWeight
  rw [ZMod.dft_apply, zmod_sum_natCast]
  have harg (a : ℕ) :
      ZMod.stdAddChar (-((a : ZMod n) * (k : ZMod n))) =
        exp (2 * Real.pi * I * (-(k * a : ℂ)) / n) := by
    rw [← Nat.cast_mul, ← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have hval (a : ℕ) (ha : a ∈ range n) : (a : ZMod n).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha)]
  rw [sum_congr rfl (fun a ha => by rw [harg, hval a ha, smul_eq_mul, mul_comm])]
  rw [sum_range_eq_add_Ico _ (by omega : 0 < n), Nat.cast_zero, zero_mul, zero_add]
  have hndvd : ¬n ∣ k := fun h => (Nat.le_of_dvd hk h).not_gt hkn
  rw [show Ico 1 n = Icc 1 (n - 1) by ext; simp only [mem_Ico, mem_Icc]; omega,
    sum_mul_additive_character hn hndvd]
  rw [div_eq_mul_inv, neg_mul, mul_neg, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

private lemma linearFourierWeight_le {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k)
    (hkn : k < n) :
    ‖linearFourierWeight n k‖ ≤ (n : ℝ) / (4 * (min k (n - k) : ℕ)) := by
  have hnR : (0 : ℝ) < n := by positivity
  rw [linearFourierWeight_eq hn hk hkn, norm_neg, norm_inv]
  have hphase : 2 * (Real.pi : ℂ) * I * (-(k : ℂ)) / n =
      I * ((-(2 * Real.pi * ((k : ℝ) / n)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hphase, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show -(2 * Real.pi * ((k : ℝ) / n)) / 2 = -(Real.pi * (k / n)) by ring,
    Real.sin_neg]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg]
  have hsin (j : ℕ) (hj : 2 * j ≤ n) :
      2 * (j : ℝ) / n ≤ |Real.sin (Real.pi * ((j : ℝ) / n))| := by
    have hj' : (j : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnR two_pos]
      exact_mod_cast (by omega : j * 2 ≤ 1 * n)
    have h := Real.mul_le_sin (x := Real.pi * ((j : ℝ) / n)) (by positivity)
      (by nlinarith [Real.pi_pos])
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero, ← mul_div_assoc] at h
    exact h.trans (le_abs_self _)
  have hlower : 2 * (min k (n - k) : ℕ) / (n : ℝ) ≤
      |Real.sin (Real.pi * (k / (n : ℝ)))| := by
    by_cases h : k ≤ n - k
    · rw [min_eq_left h]
      exact hsin k (by omega)
    · rw [min_eq_right (by omega : n - k ≤ k)]
      have hreflect : Real.pi * ((k : ℝ) / n) =
          Real.pi - Real.pi * (((n - k : ℕ) : ℝ) / n) := by
        rw [Nat.cast_sub hkn.le]
        field_simp
        ring
      rw [hreflect, Real.sin_pi_sub]
      exact hsin (n - k) (by omega)
  have hm : 0 < min k (n - k) := lt_min hk (Nat.sub_pos_of_lt hkn)
  rw [← inv_div (4 * ((min k (n - k) : ℕ) : ℝ)) (n : ℝ)]
  refine inv_anti₀ (by positivity) ?_
  linarith [show 4 * ((min k (n - k) : ℕ) : ℝ) / n = 2 * (2 * (min k (n - k) : ℕ) / n) by ring]

private lemma linear_sum_fourier {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (χ : DirichletCharacter ℂ n) (hχ : χ.Odd) :
    (∑ a ∈ Icc 1 n, (a : ℂ) * χ a) =
      ∑ k ∈ Ico 1 n, linearFourierWeight n k * charGauss χ k := by
  let : Fact (1 < n) := ⟨hn⟩
  let F (a : ZMod n) := (a.val : ℂ)
  have hsum : (∑ a ∈ Icc 1 n, (a : ℂ) * χ a) = ∑ a : ZMod n, F a * χ a := by
    rw [zmod_sum_natCast]
    rw [sum_range_eq_add_Ico _ (by omega), ← Ico_add_one_right_eq_Icc,
      sum_Ico_succ_top (by omega)]
    simp only [F, Nat.cast_zero, ZMod.val_zero, zero_add, ZMod.natCast_self, MulChar.map_zero,
      mul_zero, add_zero]
    exact sum_congr rfl fun a ha => by rw [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2]
  have hDFT (a : ZMod n) :
      F a = (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * a) * (ZMod.dft F k) := by
    have h := congrFun (ZMod.dft.symm_apply_apply F) a
    rw [ZMod.invDFT_apply] at h
    exact h.symm
  have hzero : charGauss χ 0 = 0 := by
    unfold charGauss gaussSum
    simp only [Nat.cast_zero, AddChar.mulShift_apply, zero_mul, AddChar.map_zero_eq_one, mul_one]
    have h := Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a : ZMod n => χ a)
    change (∑ a : ZMod n, χ (-a)) = _ at h
    simp_rw [hχ.eval_neg, sum_neg_distrib] at h
    exact neg_eq_self.mp h
  rw [hsum]
  conv_lhs =>
    enter [2, a]
    rw [hDFT a, mul_sum, sum_mul]
  rw [sum_comm, zmod_sum_natCast]
  have ht (k : ℕ) :
      (∑ a : ZMod n, (n : ℂ)⁻¹ * (ZMod.stdAddChar ((k : ZMod n) * a) * ZMod.dft F k) * χ a) =
        linearFourierWeight n k * charGauss χ k := by
    simp only [linearFourierWeight, charGauss, gaussSum, AddChar.mulShift_apply, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_comm (k : ZMod n) a]; ring
  simp_rw [ht]
  rw [sum_range_eq_add_Ico _ (by omega), hzero, mul_zero, zero_add]

private lemma charGauss_reflect {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (χ : DirichletCharacter ℂ n) (hχ : χ.Odd) :
    charGauss χ (n - k) = - charGauss χ k := by
  have hcast : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]
  simp only [charGauss, gaussSum, AddChar.mulShift_apply, hcast]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a : ZMod n =>
    χ a * ZMod.stdAddChar (-(k : ZMod n) * a))]
  simp only [Equiv.neg_apply, hχ.eval_neg, neg_mul, mul_neg, neg_neg, sum_neg_distrib]

private noncomputable def foldedWeight (n : ℕ) [NeZero n] (k : ℕ) : ℂ :=
  linearFourierWeight n k - linearFourierWeight n (n - k)

private lemma foldedWeight_bound {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k)
    (hh : k ≤ n / 2) : ‖foldedWeight n k‖ ≤ (n : ℝ) / k := by
  have hkn : k < n := by omega
  have hmin : min k (n - k) = k := min_eq_left (by omega)
  have hmin' : min (n - k) (n - (n - k)) = k := by
    rw [show n - (n - k) = k by omega, min_comm, hmin]
  have h₁ := linearFourierWeight_le hn hk hkn
  have h₂ := linearFourierWeight_le hn (k := n - k) (by omega) (by omega)
  rw [hmin] at h₁
  rw [hmin'] at h₂
  calc
    _ ≤ ‖linearFourierWeight n k‖ + ‖linearFourierWeight n (n - k)‖ := norm_sub_le _ _
    _ ≤ (n : ℝ) / (4 * k) + (n : ℝ) / (4 * k) := add_le_add h₁ h₂
    _ ≤ _ := by
      rw [mul_comm (4 : ℝ), div_mul_eq_div_div]
      linarith [show 0 ≤ (n : ℝ) / k by positivity]

private lemma linear_sum_fourier_folded {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hodd : Odd n)
    (χ : DirichletCharacter ℂ n) (hχ : χ.Odd) :
    (∑ a ∈ Icc 1 n, (a : ℂ) * χ a) =
      ∑ k ∈ Icc 1 (n / 2), foldedWeight n k * charGauss χ k := by
  obtain ⟨j, hj⟩ := hodd
  let F (k : ℕ) := linearFourierWeight n k * charGauss χ k
  rw [linear_sum_fourier hn χ hχ]
  change (∑ k ∈ Ico 1 n, F k) = _
  rw [← sum_Ico_consecutive F (show 1 ≤ n / 2 + 1 by omega)
    (show n / 2 + 1 ≤ n by omega)]
  have hset : Ico 1 (n / 2 + 1) = Icc 1 (n / 2) := by ext k; simp
  rw [hset]
  have hreflect := sum_Ico_reflect F 1 (show n / 2 + 1 ≤ n + 1 by omega)
  rw [show n + 1 - (n / 2 + 1) = n / 2 + 1 by omega, Nat.add_sub_cancel, hset] at hreflect
  rw [← hreflect, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkn := (mem_Icc.mp hk).2
  simp only [F, foldedWeight, charGauss_reflect (by omega : k ≤ n) χ hχ]
  ring

private def frequencyBlock (m j : ℕ) : Finset ℕ :=
  Ico (min (m + 1) ((j + 1) ^ 32)) (min (m + 1) ((j + 2) ^ 32))

private lemma sum_frequencyBlock {α : Type*} [AddCommMonoid α] (m J : ℕ) (f : ℕ → α) :
    ∑ j ∈ range J, ∑ k ∈ frequencyBlock m j, f k =
      ∑ k ∈ Ico 1 (min (m + 1) ((J + 1) ^ 32)), f k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    change (∑ k ∈ Ico 1 (min (m + 1) ((J + 1) ^ 32)), f k) +
      (∑ k ∈ Ico (min (m + 1) ((J + 1) ^ 32)) (min (m + 1) ((J + 2) ^ 32)), f k) = _
    exact sum_Ico_consecutive f (le_min (by omega) (Nat.one_le_pow _ _ (by omega)))
      (min_le_min_left _ (Nat.pow_le_pow_left (by omega) _))

private lemma sum_inv_sq_succ_le (J : ℕ) :
    (∑ j ∈ range J, ((j : ℝ) + 1)⁻¹ ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
  rw [← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range] at h
  simpa [add_comm] using h

/-- For every real sequence `a`, `(∑ j < J, a j) ^ 2 ≤ 2 * ∑ j < J, ((j + 1) * a j) ^ 2`, by
Cauchy-Schwarz with the weights `(j + 1)⁻¹`, whose squares have sum at most `2`. -/
private lemma sq_sum_le_weighted (J : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ range J, a j) ^ 2 ≤ 2 * ∑ j ∈ range J, (((j : ℝ) + 1) * a j) ^ 2 := by
  have he (j : ℕ) : ((j : ℝ) + 1)⁻¹ * (((j : ℝ) + 1) * a j) = a j :=
    inv_mul_cancel_left₀ (by positivity) _
  have h := sum_mul_sq_le_sq_mul_sq (range J) (fun j => ((j : ℝ) + 1)⁻¹)
    (fun j => ((j : ℝ) + 1) * a j)
  simp only [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (sum_inv_sq_succ_le J)
    (sum_nonneg fun _ _ => sq_nonneg _))

private lemma fourth_power_sum_bound (J : ℕ) (F : ℕ → ℂ) :
    ‖∑ j ∈ range J, F j‖ ^ 4 ≤
      8 * ∑ j ∈ range J, ((j : ℝ) + 1) ^ 6 * ‖F j‖ ^ 4 := by
  calc
    _ ≤ (∑ j ∈ range J, ‖F j‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range J) F) _
    _ = ((∑ j ∈ range J, ‖F j‖) ^ 2) ^ 2 := by ring
    _ ≤ (2 * ∑ j ∈ range J, (((j : ℝ) + 1) * ‖F j‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (sq_sum_le_weighted J _) _
    _ = 4 * (∑ j ∈ range J, (((j : ℝ) + 1) * ‖F j‖) ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * ∑ j ∈ range J, (((j : ℝ) + 1) * (((j : ℝ) + 1) * ‖F j‖) ^ 2) ^ 2) := by
      gcongr
      exact sq_sum_le_weighted J _
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      · norm_num
      · exact sum_congr rfl fun j _ => by ring

private lemma frequency_block_bound {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : ℝ) (hc : 0 < c)
    (hscale : c * n ≤ (n.totient : ℝ) * Real.log (Real.log n)) (j : ℕ) :
    (∑ χ : DirichletCharacter ℂ n,
        ‖∑ k ∈ frequencyBlock (n / 2) j, foldedWeight n k * charGauss χ k‖ ^ 4) ≤
      (4 * (2 ^ 32 : ℝ) ^ 3 * (1 + 16 * (2 ^ 32 : ℝ) / c)) *
        ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2) / ((j : ℝ) + 1) ^ 8 := by
  let m := n / 2
  let K : ℕ := (j + 1) ^ 32
  let R : ℕ := 2 ^ 32
  let t : ℝ := (j : ℝ) + 1
  let q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have ht : 1 ≤ t := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hK : 0 < K := by dsimp [K]; positivity
  by_cases htriv : m < K
  · have he : frequencyBlock m j = ∅ := by
      have hle : m + 1 ≤ (j + 2) ^ 32 := by
        exact (show m + 1 ≤ K by omega).trans (Nat.pow_le_pow_left (by omega) _)
      simp [frequencyBlock, min_eq_left (show m + 1 ≤ K by omega), min_eq_left hle, K]
    change _ ≤ _
    rw [he]
    simp only [sum_empty, norm_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), sum_const_zero]
    positivity
  have hKm : K ≤ m := by omega
  have hend : (j + 2) ^ 32 ≤ R * K := by
    dsimp [R, K]
    have h := Nat.pow_le_pow_left (show j + 2 ≤ 2 * (j + 1) by omega) 32
    rwa [mul_pow] at h
  have hmem (k : ℕ) (hk : k ∈ frequencyBlock m j) : K ≤ k ∧ k ≤ m ∧ k ≤ R * K := by
    have hk' := mem_Ico.mp hk
    change min (m + 1) K ≤ k ∧ k < min (m + 1) ((j + 2) ^ 32) at hk'
    rw [min_eq_right (by omega : K ≤ m + 1), lt_min_iff] at hk'
    exact ⟨hk'.1, by omega, (hk'.2.2.le.trans hend)⟩
  have hblock := gauss_block_fourth_moment (n := n) (R := R) hK (frequencyBlock m j)
    (fun k hk => mem_Icc.mpr ⟨by have := (hmem k hk).1; omega, (hmem k hk).2.2⟩)
    (foldedWeight n) (fun k hk => by
      have h := hmem k hk
      exact (foldedWeight_bound (by omega) (by omega) h.2.1).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h.1)))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq4 : q ^ 4 = n := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ht32 : t ^ 32 = (K : ℝ) := by
    change ((j : ℝ) + 1) ^ 32 = (((j + 1) ^ 32 : ℕ) : ℝ)
    push_cast
    rfl
  have htsmall : t ^ 8 ≤ q := by
    have hp : (t ^ 8) ^ 4 ≤ q ^ 4 := by
      rw [hq4, ← pow_mul, ht32]
      exact_mod_cast hKm.trans (Nat.div_le_self _ _)
    exact (pow_le_pow_iff_left₀ (by positivity) hq0 (by decide : (4 : ℕ) ≠ 0)).mp hp
  have hsq : Real.sqrt n = q ^ 2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul]
    exact hq4.symm
  have hlog : Real.log (Real.log n) ≤ 4 * q := by
    have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h₁ := Real.log_le_sub_one_of_pos hpos
    have h₂ := Real.log_le_rpow_div (x := (n : ℝ)) (by positivity)
      (show 0 < (1 / 4 : ℝ) by norm_num)
    change Real.log (n : ℝ) ≤ q / (1 / 4) at h₂
    linarith
  clear_value q
  have hqφ : q ^ 3 ≤ (4 / c) * n.totient := by
    have hmult : c * (n : ℝ) ≤ (n.totient : ℝ) * (4 * q) :=
      hscale.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    rw [← hq4] at hmult
    have hqp : 0 < q := htpos.trans_le (le_trans (le_self_pow₀ ht (by norm_num)) htsmall)
    have hh : (c * q ^ 3) * q ≤ (4 * (n.totient : ℝ)) * q := by
      convert hmult using 1 <;> ring
    have hcancel := le_of_mul_le_mul_right hh hqp
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hcancel)
  have hτ : t ^ 8 * n.divisors.card ≤ (8 / c) * n.totient := by
    calc
      _ ≤ q * (2 * Real.sqrt n) := by
        gcongr
        exact card_divisors_le_two_mul_sqrt n
      _ = 2 * q ^ 3 := by rw [hsq]; ring
      _ ≤ 2 * ((4 / c) * n.totient) := by gcongr
      _ = _ := by ring
  have hterm : (n.totient : ℝ) / K + 2 * R * n.divisors.card ≤
      ((1 + 16 * (R : ℝ) / c) * n.totient) / t ^ 8 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [add_mul]
    have hpower : t ^ 8 ≤ (K : ℝ) := by
      rw [← ht32]
      exact pow_le_pow_right₀ ht (by decide)
    have hmain : ((n.totient : ℝ) / K) * t ^ 8 ≤ n.totient := by
      exact (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    calc
      _ ≤ (n.totient : ℝ) + (2 * R) * ((8 / c) * n.totient) := by
        rw [show (2 * (R : ℝ) * n.divisors.card) * t ^ 8 =
          (2 * R) * (t ^ 8 * n.divisors.card) by ring]
        gcongr
      _ = _ := by ring
  refine hblock.trans ?_
  calc
    _ ≤ 4 * (R : ℝ) ^ 3 * (n : ℝ) ^ 5 * n.totient *
        (((1 + 16 * (R : ℝ) / c) * n.totient) / t ^ 8) := by gcongr
    _ = _ := by push_cast [R]; ring

open Classical in
private lemma moment_bound_without_log {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (c : ℝ) (hc : 0 < c) (hscale : c * n ≤ (n.totient : ℝ) * Real.log (Real.log n)) :
    (∑ χ : DirichletCharacter ℂ n with χ.Odd,
        ‖∑ a ∈ Icc 1 n, (a : ℂ) * χ a‖ ^ 4) ≤
      (16 * (4 * (2 ^ 32 : ℝ) ^ 3 * (1 + 16 * (2 ^ 32 : ℝ) / c))) *
        ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2) := by
  let C := 4 * (2 ^ 32 : ℝ) ^ 3 * (1 + 16 * (2 ^ 32 : ℝ) / c)
  let B (χ : DirichletCharacter ℂ n) (j : ℕ) :=
    ∑ k ∈ frequencyBlock (n / 2) j, foldedWeight n k * charGauss χ k
  have hsum (χ : DirichletCharacter ℂ n) (hχ : χ.Odd) :
      (∑ a ∈ Icc 1 n, (a : ℂ) * χ a) = ∑ j ∈ range n, B χ j := by
    rw [linear_sum_fourier_folded (by omega) hodd χ hχ]
    unfold B
    rw [sum_frequencyBlock, min_eq_left, ← Ico_add_one_right_eq_Icc]
    exact (show n / 2 + 1 ≤ n + 1 by omega).trans
      (le_self_pow₀ (by omega) (by decide))
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        8 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 6 * ‖B χ j‖ ^ 4 := by
      refine sum_le_sum fun χ hχ => ?_
      rw [hsum χ (mem_filter.mp hχ).2]
      exact fourth_power_sum_bound n (B χ)
    _ ≤ ∑ χ : DirichletCharacter ℂ n,
        8 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 6 * ‖B χ j‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = 8 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 6 *
        ∑ χ : DirichletCharacter ℂ n, ‖B χ j‖ ^ 4 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ 8 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 6 *
        (C * ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2) / ((j : ℝ) + 1) ^ 8) := by
      gcongr with j hj
      exact frequency_block_bound hn c hc hscale j
    _ = 8 * ((C * ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2)) *
        ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ ^ 2) := by
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      field_simp
    _ ≤ 8 * ((C * ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2)) * 2) := by
      gcongr
      exact sum_inv_sq_succ_le n
    _ = _ := by dsimp [C]; ring

end Helpers

open Classical in
/-- **Fourth moment of weighted odd character sums.** There is a real constant $C$ such that for
every odd integer $n \ge 3$,
$$\sum_{\chi \text{ odd}} \Bigl|\sum_{a=1}^{n} a\, \chi(a)\Bigr|^4 \le
C\, n^3 \varphi(n)^4 (\log\log n)^2,$$
where $\chi$ runs over the odd Dirichlet characters modulo $n$ (those with $\chi(-1) = -1$) and
$\varphi$ is Euler's totient function.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Corollary 1. -/
public theorem odd_character_weighted_sum_fourth_moment :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Odd n →
      ∑ χ : DirichletCharacter ℂ n with χ.Odd, ‖∑ a ∈ Icc 1 n, (a : ℂ) * χ a‖ ^ 4 ≤
        C * (n : ℝ) ^ 3 * (n.totient : ℝ) ^ 4 * Real.log (Real.log n) ^ 2
    := by
  obtain ⟨c, hc, hφ⟩ := totient_div_gg_and_sigma_div_ll_log_log.1
  let C : ℝ := 16 * (4 * (2 ^ 32 : ℝ) ^ 3 * (1 + 16 * (2 ^ 32 : ℝ) / c))
  refine ⟨C / c ^ 2, ?_⟩
  intro n hn hodd
  let : NeZero n := ⟨by omega⟩
  have hlog : 0 < Real.log (Real.log n) := by
    apply Real.log_pos
    have hle : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_three.trans_le hle)
  have hscale : c * n ≤ (n.totient : ℝ) * Real.log (Real.log n) :=
    (div_le_div_iff₀ hlog (by positivity)).mp (hφ n hn)
  have hscale' : (n : ℝ) ≤ (n.totient : ℝ) * Real.log (Real.log n) / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hscale)
  calc
    _ ≤ C * ((n : ℝ) ^ 5 * (n.totient : ℝ) ^ 2) :=
      moment_bound_without_log hn hodd c hc hscale
    _ = C * (n : ℝ) ^ 3 * (n.totient : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    _ ≤ C * (n : ℝ) ^ 3 * (n.totient : ℝ) ^ 2 *
        ((n.totient : ℝ) * Real.log (Real.log n) / c) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale' 2) (by
        dsimp [C]
        positivity)
    _ = _ := by ring

end

end MetaMathlibExt
