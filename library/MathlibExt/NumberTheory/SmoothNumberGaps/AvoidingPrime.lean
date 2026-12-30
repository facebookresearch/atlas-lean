/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Algebra.Field.Defs
import MathlibExt.NumberTheory.SmoothNumberGaps.EulerPoleCover
import MathlibExt.NumberTheory.SmoothNumberGaps.PrimePowerTests
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import MathlibExt.RingTheory.DedekindDomain.FiniteSupport

/-!
# A prime satisfying simultaneous residue tests

Choose a prime ideal with too few lifts in every radical extension and
with residue characteristic above the prescribed bound and all exponents.
Splitting then rules out the unwanted powers in the common residue field.
-/

open NumberField Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem lifts_of_split {m : ℕ} {P : {P : Ideal (𝓞 K) // Prime P}}
    [P.val.IsMaximal] (hm : m ≤ Fintype.card (P.val.primesOver (𝓞 L)))
    (hn : ∀ Q : P.val.primesOver (𝓞 L), Ideal.absNorm Q.val = Ideal.absNorm P.val) :
    HasNormLifts L m P := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m)
    (β := P.val.primesOver (𝓞 L)) (by simpa using hm)
  have hprime (Q : P.val.primesOver (𝓞 L)) : Prime Q.val :=
    (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot P.property.ne_zero Q.val)).mpr
      Q.property.1
  let g : Fin m ↪ {Q : Ideal (𝓞 L) // Prime Q} :=
    ⟨fun i => ⟨(f i).val, hprime (f i)⟩, fun _ _ e =>
      f.injective (Subtype.ext
        (congrArg (fun Q : {Q : Ideal (𝓞 L) // Prime Q} => Q.val) e))⟩
  exact ⟨g, fun i => ⟨(f i).property.2, hn (f i)⟩⟩

-- Exclude the finitely many primes containing the factorial of B.
private theorem large_prime (B : ℕ)
    {T : Set {P : Ideal (𝓞 K) // Prime P}} (hT : T.Infinite) :
    ∃ P ∈ T, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p : 𝓞 K ⧸ P.val) = 0 ∧
      (∃ r, Ideal.absNorm P.val = p ^ r) ∧
      ∀ d : ℕ, 0 < d → d ≤ B → (d : 𝓞 K ⧸ P.val) ≠ 0 := by
  have hfin := Ideal.finite_setOf_isPrime_and_mem
    (Nat.cast_ne_zero (R := 𝓞 K) |>.mpr (Nat.factorial_pos B).ne')
  obtain ⟨P, hP, hlarge⟩ := hT.exists_notMem_finite
    (hfin.preimage Subtype.val_injective.injOn)
  have : P.val.IsMaximal := (Ideal.isPrime_of_prime P.property).isMaximal P.property.ne_zero
  obtain ⟨p, r, _, hpP, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
  have hzero : (p : 𝓞 K ⧸ P.val) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.val), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have hsmall (d : ℕ) (hd : 0 < d) (hle : d ≤ B) : (d : 𝓞 K ⧸ P.val) ≠ 0 := by
    intro hz
    have hdiv : (d : 𝓞 K ⧸ P.val) ∣ B.factorial := Nat.cast_dvd_cast (Nat.dvd_factorial hd hle)
    rw [hz, zero_dvd_iff, ← map_natCast (Ideal.Quotient.mk P.val),
      Ideal.Quotient.eq_zero_iff_mem] at hdiv
    exact hlarge ⟨Ideal.isPrime_of_prime P.property, hdiv⟩
  exact ⟨P, hP, p, lt_of_not_ge (fun h => hsmall p hp.pos h hzero), hp, hzero, ⟨r, he⟩, hsmall⟩

/-- For any finite family of natural numbers `d i > 1`, finite set `S` of
naturals and natural bound `B`, there are a prime `p > B` and a field of
characteristic `p` such that, for each `i`, there is an odd exponent `n`
for which `d i` has no `n`th root in the field and every element of `S`
coprime to `d i` has one. -/
public theorem avoiding_prime {ι : Type} [Finite ι] (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (S : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∃ (F : Type) (_ : Field F), (p : F) = 0 ∧
      ∀ i, ∃ n : ℕ, Odd n ∧ (∀ y : F, y ^ n ≠ (d i : F)) ∧
        ∀ q ∈ S, (d i).Coprime q → ∃ x : F, x ^ n = (q : F) := by
  let := Fintype.ofFinite ι
  let m := Fintype.card ι + 1
  obtain ⟨K, _, _, n, z, h⟩ := power_test_field d hd (max 2 m) S
  have hr (i) := exists_radical_extension (h i).1
    ((h i).2.2.1.map_of_injective RingOfIntegers.coe_injective) (h i).2.2.2.1
  choose L f a g hL using hr
  let A := max B (max (univ.sup d) (univ.sup n))
  obtain ⟨P, hfew, p, hpA, hp, hpF, ⟨r, he⟩, hsmall⟩ :=
    large_prime A (infinite_few_lifts (K := K) L (Nat.lt_succ_self (Fintype.card ι)))
  have hP := Ideal.isPrime_of_prime P.property
  have : P.val.IsMaximal := hP.isMaximal P.property.ne_zero
  let F := 𝓞 K ⧸ P.val
  let : Field F := Ideal.Quotient.field _
  refine ⟨p, (le_max_left _ _).trans_lt hpA, hp, F, inferInstance, hpF, fun i => ?_⟩
  obtain ⟨hn, hbig, hz, _, hq⟩ := h i
  have : NeZero (n i) := ⟨hn.ne_zero⟩
  have hni : n i < p := lt_of_le_of_lt (le_sup (f := n) (mem_univ i))
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hpA))
  have hdi : d i ≤ A := (le_sup (f := d) (mem_univ i)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨n i, hn.odd_of_ne_two ((max_lt_iff.mp hbig).1.ne'), fun y hy => ?_, fun q hqS hc => ?_⟩
  · have hc : (Ideal.absNorm P.val).Coprime (n i) := by
      rw [he]
      exact Nat.Coprime.pow_left r ((Nat.coprime_primes hp hn).mpr hni.ne')
    have hz' := hz.idealQuotient_mk (fun h => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)) hc
    obtain ⟨_, hdeg, u, σ, hu, hσ⟩ := hL i
    obtain ⟨hcard, hnorm⟩ := splits_of_residue_power hdeg hu hσ P.val P.property.ne_zero hz'
      (hsmall (d i) (by have := hd i; omega) hdi) ⟨y, hy⟩
    exact hfew i (lifts_of_split ((max_lt_iff.mp hbig).2.le.trans_eq hcard.symm) hnorm)
  · obtain ⟨x, hx⟩ := hq q hqS hc
    exact ⟨Ideal.Quotient.mk P.val x, by rw [← map_pow, hx, map_natCast]⟩

end MathlibExt.NumberTheory.SmoothNumberGaps
