/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import MathlibExt.Logic.Diophantine
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.NumberTheory.Rat.PoonenIntegralitySets
import MathlibExt.NumberTheory.Rat.SumsOfQuaternionicSemilocalRings

/-!
# A Diophantine definition of the rational nonintegers

For negative parameters $a,b$, Hilbert reciprocity forces a finite ramified prime.
At each such prime we require $u=-ax^2$, $v=-by^2$ and $1/(2uv(t^2+1))$ to be integral,
using sums of reduced traces. If $t$ were integral, all of $2,u,v$ would be units there,
which rules out ramification: the prime is odd and the valuations of $a,b$ are even.

Conversely, for an odd prime $p$ of the denominator of $t$, use $a=-p$, $b=-q$ with $q$ an
auxiliary prime chosen by Dirichlet's theorem. The only finite ramified prime is $p$.
Scaling by dyadic squares makes $u,v$ lie in $[1,4]$ without changing their valuations at $p$.
For $p=2$ use $a=b=-1$ and $u=v=1$. In both cases $2uv$ has valuation one and $t^2+1$
has valuation at most $-2$, so the reciprocal is integral and lies in the real trace bounds.
-/

namespace MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted

open Rat MetaMathlibExt MvPolynomial
open scoped Pointwise

private theorem ramified_product {a b : ℚ} (ha : a < 0) (hb : b < 0)
    [DecidablePred (· ∈ quaternionRamifiedPrimes a b)] :
    ∏ᶠ p : Nat.Primes, (if p ∈ quaternionRamifiedPrimes a b then (-1 : ℤ) else 1) = -1 := by
  classical
  let A := Units.mk0 a ha.ne
  let B := Units.mk0 b hb.ne
  have h := (hilbertSymbol_product_formula A B).2
  have hr : realHilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom A)
      (Units.map (Rat.castHom ℝ).toMonoidHom B) = -1 := by
    rw [realHilbertSymbol.eq_neg_one_iff_both_neg]
    simpa [A, B] using And.intro (show (a : ℝ) < 0 by exact_mod_cast ha)
      (show (b : ℝ) < 0 by exact_mod_cast hb)
  rw [hr, neg_one_mul, neg_eq_iff_eq_neg] at h
  refine Eq.trans ?_ h
  apply finprod_congr
  intro p
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  have hm := mem_quaternionRamifiedPrimes_iff A B p
  by_cases hΔ : p ∈ quaternionRamifiedPrimes a b
  · exact (ite_eq_left hΔ).trans (hm.mp hΔ).symm
  · exact (ite_eq_right hΔ).trans ((padicHilbertSymbol.eq_one_or_neg_one
      (Units.map (Rat.castHom ℚ_[p]).toMonoidHom A)
      (Units.map (Rat.castHom ℚ_[p]).toMonoidHom B)).resolve_right (mt hm.mpr hΔ)).symm

-- Choose the second parameter to split at two and ramify at p.
private theorem auxiliary_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ q : ℕ, p < q ∧ q.Prime ∧ (q : ZMod 8) = -1 ∧ ¬IsSquare (-(q : ZMod p)) := by
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (by simp)
  have hcop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two hp2)).pow_left 3
  let e := ZMod.chineseRemainder hcop
  have hu : IsUnit ((-1 : ZMod 8), -r) :=
    Prod.isUnit_iff.mpr ⟨isUnit_one.neg, (isUnit_iff_ne_zero.mpr hr0).neg⟩
  obtain ⟨q, hq, hpr, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (hu.map e.symm) p
  have h := congrArg e he
  rw [map_natCast, e.apply_symm_apply] at h
  have h₁ : (q : ZMod 8) = -1 := congrArg Prod.fst h
  have h₂ : (q : ZMod p) = -r := congrArg Prod.snd h
  exact ⟨q, hq, hpr, h₁, by simpa [h₂] using hr⟩

private theorem val_other_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    padicValRat p (q : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hne)), Nat.cast_zero]

private theorem isolate_odd_prime {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpq : p < q) (hq : q.Prime) (hq8 : (q : ZMod 8) = -1) (hr : ¬IsSquare (-(q : ZMod p))) :
    quaternionRamifiedPrimes (-(p : ℚ)) (-(q : ℚ)) ⊆ {⟨p, hp.out⟩} := by
  classical
  have ha : -(p : ℚ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hp.out.pos)
  have hb : -(q : ℚ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hq.pos)
  let P : Nat.Primes := ⟨p, hp.out⟩
  let Q : Nat.Primes := ⟨q, hq⟩
  let Δ := quaternionRamifiedPrimes (-(p : ℚ)) (-(q : ℚ))
  have hpΔ : P ∈ Δ := by
    have hn : ¬(p : ℤ) ∣ -(q : ℤ) := by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact hp.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp.out hq).mpr hpq.ne)
    have he : residueUnitPart p (-(q : ℚ)) = -(q : ZMod p) := by
      simpa using residueUnitPart_pow_mul_intCast (k := 0) hn
    apply (mem_quaternionRamifiedPrimes_iff_of_ne_two ha.ne hb.ne P hp2).mpr
    left
    change Odd (padicValRat p _) ∧ Even (padicValRat p _) ∧ ¬IsSquare (residueUnitPart p _)
    rw [padicValRat.neg, padicValRat.self hp.out.one_lt, padicValRat.neg,
      val_other_prime hp.out hq hpq.ne, he]
    exact ⟨odd_one, Even.zero, hr⟩
  have hq2 : q ≠ 2 := by have := hp.out.two_le; omega
  have h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉ Δ := by
    have ho : Odd (-(q : ℤ)) := (hq.odd_of_ne_two hq2).natCast.neg
    have he : residueUnitPartModEight (-(q : ℚ)) = 1 := by
      simpa [hq8] using residueUnitPartModEight_two_pow_mul_intCast (k := 0) ho
    intro h
    have h' := (mem_quaternionRamifiedPrimes_iff (Units.mk0 _ ha.ne) (Units.mk0 _ hb.ne)
      ⟨2, Nat.prime_two⟩).mp h
    rw [padicHilbertSymbol_two_eq ha.ne hb.ne, he, padicValRat.neg (q : ℚ),
      val_other_prime Nat.prime_two hq hq2.symm] at h'
    norm_num [show (1 : ZMod 8).val = 1 by decide] at h'
  have hsub : Δ ⊆ ({P, Q} : Finset Nat.Primes) := by
    intro ℓ hℓ
    have hℓ2 : (ℓ : ℕ) ≠ 2 := fun h =>
      h2 ((show ℓ = ⟨2, Nat.prime_two⟩ from Subtype.ext h) ▸ hℓ)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    apply not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero ha.ne hb.ne ℓ hℓ2 _ _ hℓ
    · rw [padicValRat.neg, val_other_prime ℓ.prop hp.out (fun he => h.1 (Subtype.ext he))]
    · rw [padicValRat.neg, val_other_prime ℓ.prop hq (fun he => h.2 (Subtype.ext he))]
  -- Only p and q can now ramify. The product is already -1 at p, so q must split.
  have hprod := ramified_product ha hb
  have hne : P ≠ Q := fun h => hpq.ne (congrArg Subtype.val h)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := {P, Q}) (by
    intro ℓ hℓ
    exact hsub (by by_contra hn; exact hℓ (ite_eq_right hn))),
    Finset.prod_pair hne, ite_eq_left hpΔ] at hprod
  intro ℓ hℓ
  rcases Finset.mem_insert.mp (hsub hℓ) with h | h
  · exact h
  · have hqΔ : Q ∈ Δ := Finset.mem_singleton.mp h ▸ hℓ
    rw [ite_eq_left hqΔ] at hprod
    norm_num at hprod

-- Scaling by squares of powers of two preserves valuations at odd primes.
private theorem scale {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a : ℚ} (ha : 1 ≤ a) :
    ∃ x : ℚ, a * x ^ 2 ∈ Set.Icc 1 4 ∧ padicValRat p (a * x ^ 2) = padicValRat p a := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ha (show (1 : ℚ) < 4 by norm_num)
  refine ⟨((2 : ℚ) ^ n)⁻¹, ?_, ?_⟩
  · rw [inv_pow, ← pow_mul, mul_comm n, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num,
      ← div_eq_mul_inv]
    rw [pow_succ, mul_comm] at hn'
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by simpa using hn),
      (div_le_iff₀ (by positivity)).mpr hn'.le⟩
  · have h2 : padicValRat p 2 = 0 := by simpa using val_other_prime hp.out Nat.prime_two hp2
    rw [padicValRat.mul (by linarith) (by positivity), padicValRat.pow, padicValRat.inv,
      padicValRat.pow, h2]
    simp

private theorem parameters (p : ℕ) [hp : Fact p.Prime] :
    ∃ a b x y : ℚ, a < 0 ∧ b < 0 ∧ quaternionRamifiedPrimes a b ⊆ {⟨p, hp.out⟩} ∧
      -a * x ^ 2 ∈ Set.Icc 1 4 ∧ -b * y ^ 2 ∈ Set.Icc 1 4 ∧
      0 ≤ padicValRat p (-a * x ^ 2) ∧ 0 ≤ padicValRat p (-b * y ^ 2) ∧
      padicValRat p 2 + padicValRat p (-a * x ^ 2) + padicValRat p (-b * y ^ 2) ≤ 1 := by
  by_cases hp2 : p = 2
  · subst p
    have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self Nat.prime_two.one_lt
    refine ⟨-1, -1, 1, 1, by norm_num, by norm_num, ?_, by norm_num [h2]⟩
    intro ℓ hℓ
    by_contra hn
    have h : (ℓ : ℕ) ≠ 2 := fun h => hn (Subtype.ext h)
    exact not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero (by norm_num) (by norm_num)
      ℓ h (by simp [padicValRat.neg]) (by simp [padicValRat.neg]) hℓ
  obtain ⟨q, hpq, hq, hq8, hr⟩ := auxiliary_prime hp2
  obtain ⟨x, hx, hx'⟩ := scale hp2 (show (1 : ℚ) ≤ p by exact_mod_cast hp.out.one_lt.le)
  obtain ⟨y, hy, hy'⟩ := scale hp2 (show (1 : ℚ) ≤ q by exact_mod_cast hq.one_lt.le)
  have h2 : padicValRat p 2 = 0 := by simpa using val_other_prime hp.out Nat.prime_two hp2
  refine ⟨-p, -q, x, y, neg_neg_of_pos (Nat.cast_pos.mpr hp.out.pos),
    neg_neg_of_pos (Nat.cast_pos.mpr hq.pos), isolate_odd_prime hp2 hpq hq hq8 hr, ?_⟩
  simp [hx, hy, hx', hy', h2, padicValRat.self hp.out.one_lt, val_other_prime hp.out hq hpq.ne]

private theorem integral_iff {p : ℕ} [hp : Fact p.Prime] {u : ℚ} (hu : u ≠ 0) :
    padicNorm p u ≤ 1 ↔ 0 ≤ padicValRat p u := by
  rw [padicNorm.eq_zpow_of_ne_zero hu, zpow_le_one_iff_right₀ (by exact_mod_cast hp.out.one_lt),
    neg_nonpos]

-- Doubling the trace sum set lets us use its existing Diophantine description directly.
private def traces (a b : ℚ) : Set ℚ := reducedTraceSumSet a b + reducedTraceSumSet a b

private theorem traces_of_bound {a b u : ℚ} (ha : a < 0) (hb : b < 0) {p : ℕ} [hp : Fact p.Prime]
    (hΔ : quaternionRamifiedPrimes a b ⊆ {⟨p, hp.out⟩}) (hu : 0 < u) (hu4 : u ≤ 4)
    (hv : 0 ≤ padicValRat p u) : u ∈ traces a b := by
  rw [traces, reducedTraceSumSet_eq ha.ne hb.ne]
  refine ⟨u, ⟨?_, fun _ => ⟨by linarith, hu4⟩⟩, 0,
    ⟨fun _ _ => by simp, fun _ => by simp⟩, add_zero _⟩
  intro ℓ hℓ
  rw [show ℓ = ⟨p, hp.out⟩ from hΔ hℓ]
  exact (integral_iff hu.ne').mpr hv

private theorem val_of_traces {a b u : ℚ} (ha : a < 0) (hb : b < 0) {p : ℕ} [hp : Fact p.Prime]
    (hpΔ : ⟨p, hp.out⟩ ∈ quaternionRamifiedPrimes a b) (hu : u ∈ traces a b) (hu0 : u ≠ 0) :
    0 ≤ padicValRat p u := by
  apply (integral_iff hu0).mp
  obtain ⟨w, hw, z, hz, he⟩ := hu
  rw [reducedTraceSumSet_eq ha.ne hb.ne] at hw hz
  rw [← he]
  apply padicNorm.nonarchimedean.trans
  exact max_le (hw.1 ⟨p, hp.out⟩ hpΔ) (hz.1 ⟨p, hp.out⟩ hpΔ)

private def certificate (t a b x y z : ℚ) : Prop :=
  a ≤ 0 ∧ b ≤ 0 ∧ -a * x ^ 2 ∈ traces a b ∧ -b * y ^ 2 ∈ traces a b ∧ z ∈ traces a b ∧
    2 * (-a * x ^ 2) * (-b * y ^ 2) * (t ^ 2 + 1) * z = 1

private theorem certificate_sound {t a b x y z : ℚ} (h : certificate t a b x y z) :
    t ∉ Set.range ((↑) : ℤ → ℚ) := by
  rintro ⟨n, rfl⟩
  obtain ⟨ha, hb, hu, hv, hz, he⟩ := h
  have ha0 : a < 0 := ha.lt_of_ne (by rintro rfl; simp at he)
  have hb0 : b < 0 := hb.lt_of_ne (by rintro rfl; simp at he)
  have hx : x ≠ 0 := by rintro rfl; simp at he
  have hy : y ≠ 0 := by rintro rfl; simp at he
  have hz0 : z ≠ 0 := by rintro rfl; simp at he
  have hΔ : (quaternionRamifiedPrimes a b).Nonempty := by
    classical
    by_contra hn
    have hprod := ramified_product ha0 hb0
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hprod
  obtain ⟨⟨p, hp⟩, hpΔ⟩ := hΔ
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : -a * x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha0.ne) (pow_ne_zero _ hx)
  have hv0 : -b * y ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb0.ne) (pow_ne_zero _ hy)
  have h₁ := val_of_traces (p := p) ha0 hb0 hpΔ hu hu0
  have h₂ := val_of_traces (p := p) ha0 hb0 hpΔ hv hv0
  have h₃ := val_of_traces (p := p) ha0 hb0 hpΔ hz hz0
  have hn : 0 ≤ padicValRat p ((n : ℚ) ^ 2 + 1) := by
    rw [← Int.cast_one (R := ℚ), ← Int.cast_pow, ← Int.cast_add, padicValRat.of_int]
    positivity
  have htwo : 0 ≤ padicValRat p 2 := by
    simpa using (show 0 ≤ padicValRat p ((2 : ℕ) : ℚ) by rw [padicValRat.of_nat]; positivity)
  have h₄ := congrArg (padicValRat p) he
  have huv := mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℚ) ≠ 0) hu0) hv0
  have hn0 : (n : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  rw [padicValRat.one, padicValRat.mul (mul_ne_zero huv hn0) hz0, padicValRat.mul huv hn0,
    padicValRat.mul (mul_ne_zero two_ne_zero hu0) hv0, padicValRat.mul two_ne_zero hu0] at h₄
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : padicValRat 2 2 = 1 := by simpa using padicValRat.self Nat.prime_two.one_lt
    omega
  have heven (c s : ℚ) (hc : c < 0) (hs : s ≠ 0) (he : padicValRat p (-c * s ^ 2) = 0) :
      Even (padicValRat p c) := by
    rw [padicValRat.mul (neg_ne_zero.mpr hc.ne) (pow_ne_zero _ hs), padicValRat.neg,
      padicValRat.pow] at he
    exact ⟨-padicValRat p s, by omega⟩
  have hna := Int.not_odd_iff_even.mpr (heven a x ha0 hx (by omega))
  have hnb := Int.not_odd_iff_even.mpr (heven b y hb0 hy (by omega))
  have hram := (mem_quaternionRamifiedPrimes_iff_of_ne_two ha0.ne hb0.ne ⟨p, hp⟩ hp2).mp hpΔ
  exact hram.elim (fun h => hna h.1) (fun h => h.elim (fun h => hnb h.2.1) (fun h => hna h.1))

private theorem certificate_complete {t : ℚ} (ht : t ∉ Set.range ((↑) : ℤ → ℚ)) :
    ∃ a b x y z : ℚ, certificate t a b x y z := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht ⟨0, by simp⟩
  have hex : ∃ p : Nat.Primes, padicValRat p t < 0 := by
    by_contra! hn
    apply ht
    rw [← iInter_integralitySet_eq_range_intCast]
    simp only [Set.mem_iInter]
    intro a ha b hb
    rw [integralitySet_eq_integralAtPrimes ha.ne' hb.ne' (Or.inl ha)]
    intro p _
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact (integral_iff ht0).mpr (hn p)
  obtain ⟨⟨p, hp⟩, hpt⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  change padicValRat p t < 0 at hpt
  obtain ⟨a, b, x, y, ha, hb, hΔ, hu, hv, hu', hv', hsum⟩ := parameters p
  set u := -a * x ^ 2
  set v := -b * y ^ 2
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  have hv0 : 0 < v := zero_lt_one.trans_le hv.1
  have ht1 : 0 < t ^ 2 + 1 := by positivity
  have hpos : 1 ≤ 2 * u * v * (t ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hu.1) hv.1) (by nlinarith [sq_nonneg t])
  refine ⟨a, b, x, y, (2 * u * v * (t ^ 2 + 1))⁻¹, ha.le, hb.le,
    traces_of_bound ha hb hΔ hu0 hu.2 hu', traces_of_bound ha hb hΔ hv0 hv.2 hv',
    traces_of_bound ha hb hΔ (by positivity) ((inv_le_one_of_one_le₀ hpos).trans (by norm_num)) ?_,
    mul_inv_cancel₀ (by positivity)⟩
  have hlt : padicValRat p (t ^ 2) < padicValRat p 1 := by
    rw [padicValRat.pow, padicValRat.one]; omega
  rw [padicValRat.inv, padicValRat.mul (by positivity) ht1.ne',
    padicValRat.mul (by positivity) hv0.ne', padicValRat.mul two_ne_zero hu0.ne',
    padicValRat.add_eq_of_lt ht1.ne' (pow_ne_zero _ ht0) one_ne_zero hlt, padicValRat.pow]
  omega

private theorem nonpos_diophantine (i : Fin 6) :
    IsDiophantine (Int.castRingHom ℚ) {w : Fin 6 → ℚ | w i ≤ 0} := by
  refine isDiophantine_of_finite _ (ι := Fin 4) (κ := Unit) (fun _ =>
    X (Sum.inl i) + X (Sum.inr 0) ^ 2 + X (Sum.inr 1) ^ 2 + X (Sum.inr 2) ^ 2 +
      X (Sum.inr 3) ^ 2) fun w => ?_
  simp only [Set.mem_ofPred_eq, eval₂_add, eval₂_pow, eval₂_X, Sum.elim_inl, Sum.elim_inr,
    forall_const, ← exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff]
  constructor
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨![a, b, c, d], h⟩
  · rintro ⟨v, h⟩
    exact ⟨v 0, v 1, v 2, v 3, h⟩

private theorem certificate_diophantine :
    IsDiophantine (Int.castRingHom ℚ)
      {w : Fin 6 → ℚ | certificate (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)} := by
  let T (g : MvPolynomial (Fin 6) ℤ) :=
    isDiophantine_setOf_mem_reducedTraceSumSet_add g (X 1) (X 2) (X 1) (X 2)
  let u : MvPolynomial (Fin 6) ℤ := -X 1 * X 3 ^ 2
  let v : MvPolynomial (Fin 6) ℤ := -X 2 * X 4 ^ 2
  have he := isDiophantine_setOf_eval₂_eq_zero (Int.castRingHom ℚ)
    (C 2 * u * v * (X 0 ^ 2 + 1) * X 5 - 1)
  convert (nonpos_diophantine 1).inter ((nonpos_diophantine 2).inter
    ((T u).inter ((T v).inter ((T (X 5)).inter he)))) using 1
  ext w
  simp [certificate, traces, u, v, eval₂_neg, eval₂_pow, eval₂_sub, sub_eq_zero]

/-- **Koenigsmann: `ℚ ∖ ℤ` is a Diophantine subset of `ℚ`.** There exist a nonnegative integer
$n$ and a finite family of polynomials in $t,y_1,\ldots,y_n$ with integer coefficients such
that, for every $t \in \mathbb{Q}$, the family has a common zero $(t,y_1,\ldots,y_n)$ with
$y_i \in \mathbb{Q}$ if and only if $t$ is not an integer.

Source: J. Koenigsmann, *Defining ℤ in ℚ*, Ann. of Math. 183 (2016),
Corollary 2 (not read; unverified). -/
public theorem isDiophantineSet_compl_range_intCast_koenigsmann :
    MetaMathlibExt.IsDiophantineSet (Int.castRingHom ℚ) {t : ℚ | t ∉ Set.range ((↑) : ℤ → ℚ)} := by
  unfold IsDiophantineSet
  convert certificate_diophantine.image_eval₂ (fun _ : Fin 1 => X 0) using 1
  ext w
  simp only [Set.mem_ofPred_eq, eval₂_X]
  constructor
  · intro ht
    obtain ⟨a, b, x, y, z, h⟩ := certificate_complete ht
    exact ⟨![w 0, a, b, x, y, z], h, fun i => congrArg w (Subsingleton.elim i 0)⟩
  · rintro ⟨v, hv, hw⟩
    rw [hw 0]
    exact certificate_sound hv

end MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted
