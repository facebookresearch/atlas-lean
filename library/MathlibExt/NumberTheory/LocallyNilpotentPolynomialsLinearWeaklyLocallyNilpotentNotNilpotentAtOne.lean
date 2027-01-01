/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LocallyNilpotentPolynomials
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.FrobeniusDensity

/-!
# Linear weakly locally nilpotent polynomials at one

`MetaMathlibExt.linear_weaklyLocallyNilpotent_not_nilpotentAt_one` classifies the linear integer
polynomials whose orbit from one hits zero modulo every prime outside a finite set of primes
and never hits zero over the integers.
-/

namespace MetaMathlibExt

open Polynomial Function

private def affine {R : Type*} [Add R] [Mul R] (a b x : R) : R := a * x + b

private theorem eval_affine (a b : ℤ) : (C a * X + C b).eval = affine a b := by
  funext x
  simp [affine]

private theorem affine_iterate_mul_sub (a b r : ℤ) (n : ℕ) :
    (a - 1) * (affine a b)^[n] r = (a * r + b - r) * a ^ n - b := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, affine]
    linear_combination a * ih

private theorem affine_iterate_translation (b r : ℤ) (n : ℕ) :
    (affine 1 b)^[n] r = r + (n : ℤ) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [affine, add_mul, add_assoc]

private theorem affine_iterate_cast {p : ℕ} (a b r : ℤ) (n : ℕ) :
    (↑((affine a b)^[n] r) : ZMod p) = (affine (a : ZMod p) (b : ZMod p))^[n] (r : ZMod p) :=
  (show Function.Semiconj (Int.cast : ℤ → ZMod p) (affine a b)
      (affine (a : ZMod p) (b : ZMod p)) from fun x => by simp [affine]).iterate_right n r

private theorem affine_hits_mod_prime {a b : ℤ} {p k : ℕ} (hp : p.Prime)
    (ha : ¬ (p : ℤ) ∣ a) (hk : (affine a b)^[k] 0 = 1) :
    ∃ n, 0 < n ∧ (p : ℤ) ∣ (affine a b)^[n] 1 := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → ZMod p := affine (a : ZMod p) (b : ZMod p)
  have hf : Injective f := fun x y h =>
    mul_left_cancel₀ (fun hz => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz))
      (add_right_cancel h)
  have hperiod := hf.mem_periodicPts 0
  let t := minimalPeriod f 0
  have ht : 0 < t := minimalPeriod_pos_of_mem_periodicPts hperiod
  have hreturn : f^[t * (k + 1)] 0 = 0 :=
    (isPeriodicPt_minimalPeriod f 0).mul_const (k + 1)
  have hk' : f^[k] 0 = 1 := by
    simpa [hk, f] using (affine_iterate_cast (p := p) a b 0 k).symm
  have hle : k + 1 ≤ t * (k + 1) := by
    simpa using Nat.mul_le_mul_right (k + 1) (show 1 ≤ t from ht)
  refine ⟨t * (k + 1) - k, by omega, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  rw [affine_iterate_cast, Int.cast_one]
  change f^[t * (k + 1) - k] 1 = 0
  rwa [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

private theorem translation_criterion {A : Finset ℕ} {b : ℤ} :
    IsWeaklyLocallyNilpotentAt (X + C b) 1 ↑A ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∈ A := by
  rw [show (X + C b : ℤ[X]) = C 1 * X + C b by simp]
  have horbit (n : ℕ) : ((C 1 * X + C b).eval)^[n] 1 = 1 + (n : ℤ) * b := by
    rw [eval_affine, affine_iterate_translation]
  constructor
  · intro h p hp hd
    by_contra hpA
    obtain ⟨n, -, hn⟩ := h p hp hpA
    change (p : ℤ) ∣ ((C 1 * X + C b).eval)^[n] 1 at hn
    rw [horbit] at hn
    have hone := (dvd_add_left (dvd_mul_of_dvd_right hd (n : ℤ))).mp hn
    exact hp.ne_one (by exact_mod_cast (Int.eq_one_of_dvd_one (by positivity) hone))
  · intro h p hp hpA
    let primeFact : Fact p.Prime := ⟨hp⟩
    let z : ZMod p := -(b : ZMod p)⁻¹
    have hb : (b : ZMod p) ≠ 0 := fun hz =>
      hpA (h p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hz))
    refine ⟨z.val, ZMod.val_pos.mpr (neg_ne_zero.mpr (inv_ne_zero hb)), ?_⟩
    rw [horbit]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp [z, inv_mul_cancel₀ hb]

private theorem affine_slope_prime {A : Finset ℕ} {a b : ℤ}
    (h : IsWeaklyLocallyNilpotentAt (C a * X + C b) 1 ↑A)
    {p : ℕ} (hp : p.Prime) (hpA : p ∉ A) (hd : (p : ℤ) ∣ a) : (p : ℤ) ∣ b := by
  obtain ⟨n, hn, hdiv⟩ := h p hp hpA
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  change (p : ℤ) ∣ ((C a * X + C b).eval)^[0 + m + 1] 1 at hdiv
  rw [eval_affine, Function.iterate_succ_apply', affine] at hdiv
  exact (dvd_add_right (dvd_mul_of_dvd_left hd _)).mp hdiv

private theorem affine_with_one {A : Finset ℕ} {a : ℤ} (ha : 1 < a.natAbs)
    (hA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∈ A) :
    IsWeaklyLocallyNilpotentAt (C a * X + C 1) 1 ↑A ∧ ¬ IsNilpotentAt (C a * X + C 1) 1 := by
  constructor
  · intro p hp hpA
    simpa only [eval_affine] using
      affine_hits_mod_prime (k := 1) (b := 1) hp (fun hd => hpA (hA p hp hd))
        (by simp [affine])
  · rintro ⟨n, _, hn⟩
    change ((C a * X + C 1).eval)^[n] 1 = 0 at hn
    rw [eval_affine] at hn
    have h := affine_iterate_mul_sub a 1 1 n
    rw [hn, mul_zero] at h
    have he : a ^ (n + 1) = 1 := by
      rw [pow_succ]
      linear_combination -h
    have habs := congrArg Int.natAbs he
    rw [Int.natAbs_pow, Int.natAbs_one] at habs
    rcases Nat.pow_eq_one.mp habs with h | h <;> omega

private theorem affine_exception {A : Finset ℕ}
    (hA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ -2 → p ∈ A) :
    IsWeaklyLocallyNilpotentAt (C (-2) * X + C (-1)) 1 ↑A ∧
      ¬ IsNilpotentAt (C (-2) * X + C (-1)) 1 := by
  constructor
  · intro p hp hpA
    simpa only [eval_affine] using
      affine_hits_mod_prime (k := 2) (b := -1) hp (fun hd => hpA (hA p hp hd))
        (by norm_num [affine])
  · rintro ⟨n, _, hn⟩
    change ((C (-2) * X + C (-1)).eval)^[n] 1 = 0 at hn
    rw [eval_affine] at hn
    have h := affine_iterate_mul_sub (-2) (-1) 1 n
    rw [hn, mul_zero] at h
    have he : (-2 : ℤ) ^ (n + 2) = 1 := by
      rw [pow_add]
      linear_combination h
    have habs := congrArg Int.natAbs he
    norm_num [Int.natAbs_pow, Nat.pow_eq_one] at habs

open NumberField Filter Asymptotics
open scoped Topology BigOperators nonZeroDivisors

private noncomputable def rootCount (f : ℤ[X]) (p : ℕ) : ℕ :=
  if p.Prime then Nat.card {x : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot x} else 0

-- Clear the denominators of a finite set of integral generators in the power basis.
private theorem exponent_ne_zero_of_adjoin_eq_top {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.RingOfIntegers.exponent θ ≠ 0 := by
  classical
  have hmultiple (x : 𝓞 K) : ∃ d : ℤ, d ≠ 0 ∧
      (d : 𝓞 K) * x ∈ Algebra.adjoin ℤ {θ} := by
    have hx : (x : K) ∈ Algebra.adjoin ℚ { (θ : K) } := by rw [hθ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q, hq⟩ := hx
    obtain ⟨d, hd, hq'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) q, ?_⟩
    apply RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (aeval θ _) = algebraMap (𝓞 K) K ((d : 𝓞 K) * x)
    rw [map_mul, map_intCast]
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ, hq']
    simp only [zsmul_eq_mul, map_mul, map_intCast]
    exact congrArg (fun y : K => (d : K) * y) hq
  choose d hdn hdm using hmultiple
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  let D := ∏ x ∈ s, d x
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hdn x
  have hmem (x : 𝓞 K) : (D : 𝓞 K) * x ∈ Algebra.adjoin ℤ {θ} := by
    have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 K)) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (f := d) hx
      change D = d x * e at he
      rw [he, Int.cast_mul, mul_assoc, mul_left_comm]
      exact (Algebra.adjoin ℤ {θ}).mul_mem (Subalgebra.intCast_mem _ _) (hdm x)
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add] using (Algebra.adjoin ℤ {θ}).add_mem hx hy
    | smul z x _ hx =>
      rw [mul_smul_comm]
      exact (Algebra.adjoin ℤ {θ}).smul_mem hx z
  rw [NumberField.RingOfIntegers.exponent, Ne, Ideal.absNorm_eq_zero_iff]
  intro h
  have hm : D ∈ (conductor ℤ θ).under ℤ := by
    exact mem_conductor_iff.mpr hmem
  exact hD (by rwa [h, Ideal.mem_bot] at hm)

set_option maxHeartbeats 800000 in
-- Elaborating the prime-to-factor equivalence unfolds several quotient and subtype instances.
private theorem degOneCount_eq_rootCount {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) {p : ℕ} (hp : p.Prime) (he : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) :
    FrobeniusDensity.degOneCount K p = rootCount (minpoly ℤ θ) p := by
  classical
  let primeFact : Fact p.Prime := ⟨hp⟩
  rw [FrobeniusDensity.degOneCount_of_prime K hp, ← Nat.card_coe_set_eq, rootCount, ite_eq_left hp]
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod he
  have hdegree (P : (FrobeniusDensity.ratPrimeIdeal p).primesOver (𝓞 K)) :
      Nat.card ((𝓞 K) ⧸ P.1) = p ↔ (e P).1.natDegree = 1 := by
    let primeIdeal := P.2.1
    let liesOver := P.2.2
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.pow_inertiaDeg p P.1,
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply he]
    exact ⟨fun h => (Nat.pow_right_injective hp.two_le) (h.trans (pow_one p).symm),
      fun h => by rw [h, pow_one]⟩
  have hroot (x : ZMod p) :
      (X - C x) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p ↔
        ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot x := by
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, dvd_iff_isRoot]
    exact ⟨fun h => h.2.2, fun h => ⟨irreducible_X_sub_C x, monic_X_sub_C x, h⟩⟩
  have hform (Q : NumberField.RingOfIntegers.monicFactorsMod θ p) (hdeg : Q.1.natDegree = 1) :
      X - C (-(Q.1.coeff 0)) = Q.1 := by
    simpa only [map_neg, sub_neg_eq_add] using
      ((NumberField.RingOfIntegers.monic_monicFactorsMod Q).eq_X_add_C hdeg).symm
  apply Nat.card_congr
  refine
    { toFun := fun P => ⟨-((e ⟨P.1, P.2.1⟩).1.coeff 0), ?_⟩
      invFun := fun x => ⟨(e.symm ⟨X - C x.1, (hroot x.1).mpr x.2⟩).1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (hroot _).mp
    rw [hform (e ⟨P.1, P.2.1⟩) ((hdegree ⟨P.1, P.2.1⟩).mp P.2.2)]
    exact (e ⟨P.1, P.2.1⟩).2
  · let Q : NumberField.RingOfIntegers.monicFactorsMod θ p := ⟨X - C x.1, (hroot x.1).mpr x.2⟩
    refine ⟨(e.symm Q).2, (hdegree (e.symm Q)).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact natDegree_X_sub_C _
  · intro P
    let Q := e ⟨P.1, P.2.1⟩
    have heq := hform Q ((hdegree ⟨P.1, P.2.1⟩).mp P.2.2)
    let Q' : NumberField.RingOfIntegers.monicFactorsMod θ p :=
      ⟨X - C (-(Q.1.coeff 0)), by rw [heq]; exact Q.2⟩
    have hinv : e.symm Q' = ⟨P.1, P.2.1⟩ := e.symm_apply_eq.mpr (Subtype.ext heq)
    exact Subtype.ext (congrArg (fun I : (FrobeniusDensity.ratPrimeIdeal p).primesOver (𝓞 K) =>
      I.1) hinv)
  · intro x
    apply Subtype.ext
    let Q : NumberField.RingOfIntegers.monicFactorsMod θ p := ⟨X - C x.1, (hroot x.1).mpr x.2⟩
    change -(e (e.symm Q)).1.coeff 0 = x.1
    rw [e.apply_symm_apply]
    simp [Q]

private noncomputable def rootTerm (f : ℤ[X]) (S : Finset ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  (if p ∈ S then 0 else (rootCount f p : ℝ)) * (p : ℝ) ^ (-s)

set_option maxHeartbeats 1200000 in
-- Comparing the minimal polynomials uses the rational and integral algebra towers of AdjoinRoot.
private theorem rootTerm_asymptotic {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ))) :
    ∃ T : Finset ℕ, ∀ S : Finset ℕ, T ⊆ S →
      (∀ s : ℝ, 1 < s → Summable (rootTerm f S s)) ∧
        (fun s : ℝ => (∑' p, rootTerm f S s p) + Real.log (s - 1)) =O[𝓝[>] 1]
          (fun _ => (1 : ℝ)) := by
  classical
  let g := f.map (algebraMap ℤ ℚ)
  have hg : g.Monic := hm.map _
  let irreducibleFact : Fact (Irreducible g) := ⟨hi⟩
  let K := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  have hroot : aeval (AdjoinRoot.root g) f = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_zero]
  let θ : 𝓞 K := ⟨AdjoinRoot.root g, ⟨f, hm, hroot⟩⟩
  have hmin : minpoly ℤ θ = f := by
    apply (Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)
    rw [← NumberField.RingOfIntegers.minpoly_coe,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hg
  have hexp : NumberField.RingOfIntegers.exponent θ ≠ 0 := by
    apply exponent_ne_zero_of_adjoin_eq_top
    exact pb.adjoin_gen_eq_top
  refine ⟨(NumberField.RingOfIntegers.exponent θ).primeFactors, fun S hS => ?_⟩
  have heq (s : ℝ) (p : ℕ) : rootTerm f S s p =
      (if p ∈ S then 0 else (FrobeniusDensity.degOneCount K p : ℝ)) * (p : ℝ) ^ (-s) := by
    by_cases hps : p ∈ S
    · simp [rootTerm, hps]
    by_cases hp : p.Prime
    · have hd : ¬ p ∣ NumberField.RingOfIntegers.exponent θ := fun hd =>
        hps (hS (Nat.mem_primeFactors.mpr ⟨hp, hd, hexp⟩))
      have h := degOneCount_eq_rootCount θ hp hd
      rw [hmin] at h
      simp only [rootTerm, ite_eq_right hps]
      rw [h]
    · simp [rootTerm, rootCount, hps, hp, FrobeniusDensity.degOneCount_of_not_prime]
  have hf (s : ℝ) : rootTerm f S s =
      fun p => (if p ∈ S then 0 else (FrobeniusDensity.degOneCount K p : ℝ)) * (p : ℝ) ^ (-s) :=
    funext (heq s)
  simp only [hf]
  exact ⟨fun s hs => FrobeniusDensity.summable_degOne_term K S hs,
    FrobeniusDensity.degOneSum_add_log_isBigO K S⟩

private noncomputable def binomial (l : ℕ) (a : ℤ) : ℤ[X] := X ^ l - C a

private theorem binomial_monic {l : ℕ} (hl : 0 < l) (a : ℤ) :
    (binomial l a).Monic := monic_X_pow_sub_C _ hl.ne'

private theorem rootCount_binomial {l p : ℕ} (hp : p.Prime) (a : ℤ) :
    rootCount (binomial l a) p = Nat.card {x : ZMod p // x ^ l = (a : ZMod p)} := by
  rw [rootCount, ite_eq_left hp]
  apply Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp [binomial, IsRoot, sub_eq_zero]

private theorem card_pow_eq_of_root {F : Type*} [Field F] {l : ℕ}
    {x y : F} (hy : y ≠ 0) (h : y ^ l = x) :
    Nat.card {z : F // z ^ l = x} = Nat.card {z : F // z ^ l = 1} := by
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.1 / y, by simp [div_pow, z.2, ← h, pow_ne_zero _ hy]⟩
      invFun := fun z => ⟨z.1 * y, by simp [mul_pow, z.2, h]⟩
      left_inv := fun z => Subtype.ext (div_mul_cancel₀ _ hy)
      right_inv := fun z => Subtype.ext (mul_div_cancel_right₀ _ hy) }

private theorem rootCount_unity {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p ≠ l) :
    rootCount (binomial l 1) p =
      rootCount (X - 1) p + rootCount (cyclotomic l ℤ) p := by
  classical
  let primeFact : Fact p.Prime := ⟨hp⟩
  let exponentPrime : Fact l.Prime := ⟨hl⟩
  have hfactor : binomial l 1 = (X - 1) * cyclotomic l ℤ := by
    rw [binomial, C_1, mul_comm, cyclotomic_prime_mul_X_sub_one]
  have hl' : (l : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff l p).mp hz
    exact hpl (((Nat.dvd_prime hl).mp hd).resolve_left hp.ne_one)
  have hnon : ¬ ((cyclotomic l ℤ).map (Int.castRingHom (ZMod p))).IsRoot 1 := by
    simpa [IsRoot, map_cyclotomic, cyclotomic_prime (ZMod p) l] using hl'
  simp only [rootCount, ite_eq_left hp, hfactor, Polynomial.map_mul]
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact
    { toFun := fun x => if h : ((X - 1 : ℤ[X]).map (Int.castRingHom (ZMod p))).IsRoot x.1
        then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1, by
          have hx := x.2
          rw [IsRoot, eval_mul, mul_eq_zero] at hx
          exact hx.resolve_left h⟩
      invFun := Sum.elim
        (fun x => ⟨x.1, by rw [IsRoot, eval_mul, mul_eq_zero]; exact Or.inl x.2⟩)
        (fun x => ⟨x.1, by rw [IsRoot, eval_mul, mul_eq_zero]; exact Or.inr x.2⟩)
      left_inv := fun x => by dsimp; split <;> rfl
      right_inv := by
        intro x
        rcases x with x | x
        · dsimp only [Sum.elim_inl]
          split
          · rfl
          · rename_i h
            exact (h x.2).elim
        · have hx : ¬ ((X - 1 : ℤ[X]).map (Int.castRingHom (ZMod p))).IsRoot x.1 := by
            intro h
            have h' : x.1 = 1 := by simpa [IsRoot, sub_eq_zero] using h
            exact hnon (h' ▸ x.2)
          dsimp only [Sum.elim_inr]
          split
          · rename_i h
            exact (hx h).elim
          · rfl }

private def radicand (l : ℕ) (a b d : ℤ) (i : Fin l) : ℤ :=
  b * d ^ (l - 1) * a ^ (l - (i : ℕ))

private theorem rootCount_ineq {l p : ℕ} (hl : l.Prime) (hp : p.Prime)
    {a b d : ℤ} (ha : (a : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    {n : ℕ} (hn : (d : ZMod p) * (a : ZMod p) ^ n = (b : ZMod p)) :
    (l - 1) * rootCount (binomial l a) p + rootCount (binomial l 1) p ≤
      ∑ i : Fin l, rootCount (binomial l (radicand l a b d i)) p := by
  classical
  let primeFact : Fact p.Prime := ⟨hp⟩
  let k := Nat.card {z : ZMod p // z ^ l = 1}
  have hunity : rootCount (binomial l 1) p = k := by rw [rootCount_binomial hp]; simp [k]
  rw [hunity]
  have hrad (i : Fin l) :
      (radicand l a b d i : ZMod p) =
        (d : ZMod p) ^ l * (a : ZMod p) ^ (n + (l - (i : ℕ))) := by
    unfold radicand
    push_cast
    have hdp : (d : ZMod p) ^ (l - 1) * (d : ZMod p) = (d : ZMod p) ^ l := by
      rw [← pow_succ, Nat.sub_add_cancel hl.one_le]
    rw [← hn, pow_add, ← hdp]
    ring
  have hcount (i : Fin l) (y : ZMod p) (hy : y ≠ 0)
      (h : y ^ l = (radicand l a b d i : ZMod p)) :
      rootCount (binomial l (radicand l a b d i)) p = k := by
    rw [rootCount_binomial hp, card_pow_eq_of_root hy h]
  by_cases h : ∃ x : ZMod p, x ^ l = (a : ZMod p)
  · obtain ⟨x, hx⟩ := h
    have hx0 : x ≠ 0 := fun h0 => ha (by simp [h0, hl.ne_zero] at hx; exact hx.symm)
    have hleft : rootCount (binomial l a) p = k := by
      rw [rootCount_binomial hp, card_pow_eq_of_root hx0 hx]
    have hright (i : Fin l) : rootCount (binomial l (radicand l a b d i)) p = k := by
      let m := n + (l - (i : ℕ))
      refine hcount i ((d : ZMod p) * x ^ m) (mul_ne_zero hd (pow_ne_zero _ hx0)) ?_
      rw [mul_pow, ← pow_mul, Nat.mul_comm m l, pow_mul, hx, hrad]
    simp only [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hl.one_le]
    exact le_rfl
  · have hleft : rootCount (binomial l a) p = 0 := by
      rw [rootCount_binomial hp]
      let emptyRoots : IsEmpty {z : ZMod p // z ^ l = (a : ZMod p)} := ⟨fun z => h ⟨z.1, z.2⟩⟩
      exact Nat.card_of_isEmpty
    let j : Fin l := ⟨n % l, Nat.mod_lt _ hl.pos⟩
    let m := n + (l - (j : ℕ))
    have hm : m = l * (n / l + 1) := by
      have hn' := Nat.mod_add_div n l
      have hj := j.isLt
      dsimp [m, j] at *
      rw [Nat.mul_succ]
      omega
    have hj := hcount j ((d : ZMod p) * (a : ZMod p) ^ (n / l + 1))
      (mul_ne_zero hd (pow_ne_zero _ ha)) (by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (n / l + 1) l, hrad, ← hm])
    rw [hleft, mul_zero, zero_add, ← hj]
    exact Finset.single_le_sum (f := fun i => rootCount (binomial l (radicand l a b d i)) p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

-- Each irreducible polynomial contributes one copy of the logarithmic singularity.
private theorem rootCount_contradiction {l : ℕ} (hl : l.Prime) {a b d : ℤ} (S₀ : Finset ℕ)
    (hlocal : ∀ p : ℕ, p.Prime → p ∉ S₀ →
      (a : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
        ∃ n : ℕ, (d : ZMod p) * (a : ZMod p) ^ n = (b : ZMod p))
    (ha : Irreducible ((binomial l a).map (algebraMap ℤ ℚ)))
    (hb : ∀ i : Fin l, Irreducible ((binomial l (radicand l a b d i)).map (algebraMap ℤ ℚ))) :
    False := by
  classical
  let P := binomial l a
  let Q : ℤ[X] := X - 1
  let R := cyclotomic l ℤ
  let F (i : Fin l) := binomial l (radicand l a b d i)
  obtain ⟨T₁, h₁⟩ := rootTerm_asymptotic (f := P) (binomial_monic hl.pos _) ha
  obtain ⟨T₂, h₂⟩ := rootTerm_asymptotic (f := Q) (by simpa [Q, C_1] using
    (monic_X_sub_C (1 : ℤ))) (by simpa [Q, C_1] using irreducible_X_sub_C (1 : ℚ))
  obtain ⟨T₃, h₃⟩ := rootTerm_asymptotic (f := R) (cyclotomic.monic _ _) (by
    rw [show R.map (algebraMap ℤ ℚ) = cyclotomic l ℚ from map_cyclotomic _ _]
    exact cyclotomic.irreducible_rat hl.pos)
  choose T hT using fun i : Fin l => rootTerm_asymptotic (f := F i)
    (binomial_monic hl.pos _) (hb i)
  let S := insert l (S₀ ∪ T₁ ∪ T₂ ∪ T₃ ∪ Finset.univ.biUnion T)
  have h₁' := h₁ S (by intro p hp; simp [S, hp])
  have h₂' := h₂ S (by intro p hp; simp [S, hp])
  have h₃' := h₃ S (by intro p hp; simp [S, hp])
  have hT' (i : Fin l) := hT i S (by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr ⟨i, hp⟩))
  let U (f : ℤ[X]) (s : ℝ) := ∑' p, rootTerm f S s p
  let V (f : ℤ[X]) (s : ℝ) := U f s + Real.log (s - 1)
  let c : ℝ := ((l - 1 : ℕ) : ℝ)
  have hc : (l : ℝ) = c + 1 := by
    dsimp [c]
    exact_mod_cast (show l = l - 1 + 1 by have := hl.one_le; omega)
  have hsum (s : ℝ) (hs : 1 < s) : c * U P s + U Q s + U R s ≤ ∑ i, U (F i) s := by
    have hst (p : ℕ) : c * rootTerm P S s p + rootTerm Q S s p + rootTerm R S s p ≤
        ∑ i, rootTerm (F i) S s p := by
      by_cases hpS : p ∈ S
      · simp [rootTerm, hpS]
      by_cases hp : p.Prime
      · have hp₀ : p ∉ S₀ := fun h => hpS (by simp [S, h])
        have hpl : p ≠ l := fun h => hpS (by simp [S, h])
        obtain ⟨ha', hd', n, hn⟩ := hlocal p hp hp₀
        have hi := rootCount_ineq hl hp ha' hd' hn
        rw [rootCount_unity hl hp hpl] at hi
        have hi' : c * (rootCount P p : ℝ) + rootCount Q p + rootCount R p ≤
            ∑ i, (rootCount (F i) p : ℝ) := by
          dsimp [c, P, Q, R, F]
          exact_mod_cast (show (l - 1) * rootCount (binomial l a) p +
            rootCount (X - 1) p + rootCount (cyclotomic l ℤ) p ≤
            ∑ i, rootCount (binomial l (radicand l a b d i)) p by omega)
        simpa only [rootTerm, ite_eq_right hpS, add_mul, mul_assoc, Finset.sum_mul] using
          mul_le_mul_of_nonneg_right hi' (Real.rpow_nonneg (by positivity) _)
      · simp [rootTerm, rootCount, hpS, hp]
    have hs₁ := (h₁'.1 s hs).mul_left c
    have hs₂ := h₂'.1 s hs
    have hs₃ := h₃'.1 s hs
    have hsF (i : Fin l) := (hT' i).1 s hs
    have hsineq := ((hs₁.add hs₂).add hs₃).tsum_le_tsum hst
      (summable_sum fun i _ => hsF i)
    rw [Summable.tsum_add (hs₁.add hs₂) hs₃, Summable.tsum_add hs₁ hs₂,
      tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hsF i)] at hsineq
    exact hsineq
  let G (s : ℝ) := (∑ i, V (F i) s) - c * V P s - V Q s - V R s
  have hG : G =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    have h := IsBigO.sum (s := Finset.univ) fun i _ => (hT' i).2
    simpa only [G, V, U, Finset.sum_apply] using
      (((h.sub (h₁'.2.const_mul_left c)).sub h₂'.2).sub h₃'.2)
  obtain ⟨C, hC⟩ := hG.bound
  have hlog : Tendsto (fun s : ℝ => Real.log (s - 1)) (𝓝[>] 1) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using (((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have he := hC.and ((hlog.eventually (eventually_lt_atBot (-C))).and self_mem_nhdsWithin)
  obtain ⟨s, hsC, hslog, hs⟩ := he.exists
  have hsC' : G s ≤ C := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hsC)
  have hsG : G s =
      (∑ i, U (F i) s) - c * U P s - U Q s - U R s - Real.log (s - 1) := by
    simp only [G, V, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hc]
    ring
  rw [hsG] at hsC'
  linarith [hsum s hs]

private noncomputable def primeVal (q : ℕ) (a : ℤ) : ℤ := padicValRat q (a : ℚ)

private theorem primeVal_eq_multiplicity (q : ℕ) (a : ℤ) :
    primeVal q a = (multiplicity q a.natAbs : ℤ) := padicValRat.of_int

private theorem primeVal_rad {l q : ℕ} (hq : q.Prime) {a b d : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (i : Fin l) :
    primeVal q (radicand l a b d i) =
      primeVal q b + (↑(l - 1 : ℕ) : ℤ) * primeVal q d +
        (↑(l - (i : ℕ) : ℕ) : ℤ) * primeVal q a := by
  let primeFact : Fact q.Prime := ⟨hq⟩
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold primeVal radicand
  push_cast only [Int.cast_mul, Int.cast_pow]
  rw [padicValRat.mul (mul_ne_zero hb' (pow_ne_zero _ hd')) (pow_ne_zero _ ha'),
    padicValRat.mul hb' (pow_ne_zero _ hd'), padicValRat.pow, padicValRat.pow]

-- A nonzero determinant of two prime valuation vectors survives modulo a large prime l.
private theorem primeVal_proportional {a b d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (S : Finset ℕ)
    (hlocal : ∀ p : ℕ, p.Prime → p ∉ S →
      (a : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
        ∃ n : ℕ, (d : ZMod p) * (a : ZMod p) ^ n = (b : ZMod p))
    (q : ℕ) (hq : q.Prime) (hqa : 0 < primeVal q a) :
    ∀ p : ℕ, p.Prime →
      primeVal q a * (primeVal p b - primeVal p d) =
        (primeVal q b - primeVal q d) * primeVal p a := by
  intro p hp
  by_contra hdet
  let D := primeVal q a * (primeVal p b - primeVal p d) -
    (primeVal q b - primeVal q d) * primeVal p a
  have hD : D ≠ 0 := sub_ne_zero.mpr hdet
  obtain ⟨l, hlarge, hl⟩ :=
    Nat.exists_infinite_primes (max (primeVal q a).natAbs D.natAbs + 1)
  have ha_irred : Irreducible ((binomial l a).map (algebraMap ℤ ℚ)) := by
    simp only [binomial, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C]
    apply irreducible_X_pow_sub_C_of_prime hl
    intro x hx
    let primeFact : Fact q.Prime := ⟨hq⟩
    have h := congrArg (padicValRat q) hx
    rw [padicValRat.pow] at h
    have hdiv : (l : ℤ) ∣ primeVal q a := ⟨_, h.symm⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hqa.ne')
      (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
    omega
  refine rootCount_contradiction hl S hlocal ha_irred fun i => ?_
  simp only [binomial, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C]
  apply irreducible_X_pow_sub_C_of_prime hl
  intro x hx
  have hdiv (r : ℕ) (hr : r.Prime) :
      (l : ℤ) ∣ primeVal r b - primeVal r d - (i : ℕ) * primeVal r a := by
    let primeFact : Fact r.Prime := ⟨hr⟩
    have h := congrArg (padicValRat r) hx
    rw [padicValRat.pow] at h
    change (l : ℤ) * padicValRat r x = primeVal r (radicand l a b d i) at h
    rw [primeVal_rad hr ha hb hd] at h
    push_cast [Nat.cast_sub hl.one_le, Nat.cast_sub i.isLt.le] at h
    refine ⟨padicValRat r x - primeVal r d - primeVal r a, ?_⟩
    linear_combination -h
  obtain ⟨u, hu⟩ := hdiv p hp
  obtain ⟨v, hv⟩ := hdiv q hq
  have hdvd : (l : ℤ) ∣ D := by
    refine ⟨primeVal q a * u - primeVal p a * v, ?_⟩
    unfold D
    linear_combination primeVal q a * hu - primeVal p a * hv
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hD)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
  omega

-- Bang–Zsigmondy supplies a residue field in which a given positive base has order N.
private theorem exists_orderOf_natCast {a N : ℕ} (ha : 1 < a) (hN : 6 < N) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ orderOf (a : ZMod p) = N := by
  obtain ⟨p, hp⟩ := bangZsigmondy_exists_primitivePrimeDivisor
    (b := 1) (n := N) zero_lt_one ha (Nat.coprime_one_right _) (by omega)
    (by rintro (⟨_, _, h⟩ | ⟨h, _⟩) <;> omega)
  let primeFact : Fact p.Prime := ⟨hp.prime⟩
  have hpow (n : ℕ) : (a : ZMod p) ^ n = 1 ↔ (p : ℤ) ∣ (a : ℤ) ^ n - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.symm
  have hNpow : (a : ZMod p) ^ N = 1 := (hpow N).mpr (by simpa using hp.dvd)
  have hpos : 0 < orderOf (a : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, by omega, hNpow⟩)
  have hle := orderOf_le_of_pow_eq_one (by omega : 0 < N) hNpow
  have heq : orderOf (a : ZMod p) = N := by
    by_contra hne
    exact hp.not_dvd_of_lt hpos (lt_of_le_of_ne hle hne)
      (by simpa using (hpow _).mp (pow_orderOf_eq_one (a : ZMod p)))
  have haz : (a : ZMod p) ≠ 0 := fun hz => by simp [hz, show N ≠ 0 by omega] at hNpow
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one haz)
  rw [heq] at hdvd
  exact ⟨p, hp.prime, by have := Nat.le_of_dvd (by have := hp.prime.two_le; omega) hdvd; omega, heq⟩

private theorem affine_val_relation_to_powers {a b d : ℤ} (ha : 1 < a.natAbs)
    (hb : b ≠ 0) (hd : d ≠ 0) {s r : ℕ} (hs : 0 < s)
    (hval : ∀ p : ℕ, p.Prime →
      (s : ℤ) * (primeVal p b - primeVal p d) = (r : ℤ) * primeVal p a)
    (S : Finset ℕ)
    (hlocal : ∀ p : ℕ, p.Prime → p ∉ S →
      (a : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
        ∃ n : ℕ, (d : ZMod p) * (a : ZMod p) ^ n = (b : ZMod p)) :
    ∃ k : ℕ, b = d * a ^ k := by
  classical
  have hb₀ : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hd₀ : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have ha₀ : a.natAbs ≠ 0 := by omega
  have habs : b.natAbs ^ s = d.natAbs ^ s * a.natAbs ^ r := by
    apply (Nat.eq_iff_prime_multiplicity_eq _ _ (pow_ne_zero _ hb₀)
      (mul_ne_zero (pow_ne_zero _ hd₀) (pow_ne_zero _ ha₀))).mpr
    intro p hp
    let primeFact : Fact p.Prime := ⟨hp⟩
    rw [Nat.multiplicity_mul (pow_ne_zero _ hd₀) (pow_ne_zero _ ha₀)]
    simp only [Nat.multiplicity_pow]
    have h := hval p hp
    simp only [primeVal_eq_multiplicity] at h
    exact_mod_cast (show (s : ℤ) * multiplicity p b.natAbs =
      (s : ℤ) * multiplicity p d.natAbs + (r : ℤ) * multiplicity p a.natAbs by
        linear_combination h)
  have hsq : (b ^ 2) ^ s = (d ^ 2) ^ s * (a ^ 2) ^ r := by
    have h := congrArg (fun n : ℕ => (n : ℤ) ^ 2) habs
    push_cast at h
    simpa only [mul_pow, pow_right_comm _ _ (2 : ℕ), sq_abs] using h
  let N := s * (S.sup id + 7)
  have hN : S.sup id + 7 ≤ N := by
    simpa [N] using Nat.mul_le_mul_right (S.sup id + 7) hs
  obtain ⟨p, hp, hpN, hord⟩ := exists_orderOf_natCast (a := (a ^ 2).natAbs)
    (by rw [Int.natAbs_pow]; exact one_lt_pow₀ ha (by decide)) (by omega : 6 < N)
  let primeFact : Fact p.Prime := ⟨hp⟩
  have hpS : p ∉ S := fun h => by
    have : p ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  obtain ⟨hap, hdp, n, hn⟩ := hlocal p hp hpS
  have hsqcast : ((b : ZMod p) ^ 2) ^ s =
      ((d : ZMod p) ^ 2) ^ s * ((a : ZMod p) ^ 2) ^ r := by
    simpa only [Int.cast_pow, Int.cast_mul] using congrArg (Int.cast : ℤ → ZMod p) hsq
  have hbase : ((b : ZMod p) ^ 2) ^ s =
      ((d : ZMod p) ^ 2) ^ s * ((a : ZMod p) ^ 2) ^ (n * s) := by
    rw [← hn, mul_pow, mul_pow, pow_right_comm (a : ZMod p) n 2, pow_mul]
  have hpow := mul_left_cancel₀ (pow_ne_zero s (pow_ne_zero 2 hdp)) (hbase.symm.trans hsqcast)
  have hord' : orderOf ((a : ZMod p) ^ 2) = N := by
    have h : (((a ^ 2).natAbs : ℕ) : ZMod p) = (a : ZMod p) ^ 2 := by
      have hz : (↑((a ^ 2).natAbs) : ℤ) = a ^ 2 :=
        Int.natAbs_of_nonneg (sq_nonneg a)
      simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (Int.cast : ℤ → ZMod p) hz
    rwa [← h]
  have hmod : n * s ≡ r [MOD N] := by
    let z := Units.mk0 ((a : ZMod p) ^ 2) (pow_ne_zero 2 hap)
    have hz : orderOf z = N := orderOf_units.symm.trans hord'
    rw [← hz]
    exact pow_eq_pow_iff_modEq.mp (show z ^ (n * s) = z ^ r from Units.ext hpow)
  have hsdiv : s ∣ r :=
    (hmod.dvd_iff (dvd_mul_right s _)).mp (dvd_mul_left s _)
  obtain ⟨k, hk⟩ := hsdiv
  rw [hk, Nat.mul_comm s k, pow_mul, ← mul_pow] at habs
  have heq : b.natAbs = (d * a ^ k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hs.ne').mp habs
  rcases Int.natAbs_eq_natAbs_iff.mp heq with h | h
  · exact ⟨k, h⟩
  exfalso
  -- An odd order for the signed slope rules out the remaining sign.
  let M := 2 * (S.sup id + 7) + 1
  have hM : Odd M := ⟨S.sup id + 7, rfl⟩
  let J := if 0 ≤ a then M else 2 * M
  have hJM : M ≤ J := by dsimp [J]; split <;> omega
  obtain ⟨p', hp', hpJ, hJ⟩ := exists_orderOf_natCast ha (by dsimp [M] at hJM; omega : 6 < J)
  let signPrimeFact : Fact p'.Prime := ⟨hp'⟩
  have hp'S : p' ∉ S := fun h' => by
    have : p' ≤ S.sup id := Finset.le_sup (f := id) h'
    dsimp [M] at hJM
    omega
  obtain ⟨ha', hd', n', hn'⟩ := hlocal p' hp' hp'S
  have hMpow : (a : ZMod p') ^ M = 1 := by
    by_cases hs : 0 ≤ a
    · have hz : ((a.natAbs : ℕ) : ZMod p') = (a : ZMod p') := by
        simpa only [Int.cast_natCast] using
          congrArg (Int.cast : ℤ → ZMod p') (Int.natAbs_of_nonneg hs)
      rw [hz, show J = M by simp [J, hs]] at hJ
      rw [← hJ, pow_orderOf_eq_one]
    · have hz : ((a.natAbs : ℕ) : ZMod p') = -(a : ZMod p') := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → ZMod p') (show (a.natAbs : ℤ) = -a by omega)
      rw [show J = 2 * M by simp [J, hs]] at hJ
      have hsquare : ((a.natAbs : ZMod p') ^ M) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, ← hJ, pow_orderOf_eq_one]
      have hne : (a.natAbs : ZMod p') ^ M ≠ 1 := fun h' => by
        have hdvd := orderOf_dvd_of_pow_eq_one h'
        rw [hJ] at hdvd
        have := Nat.le_of_dvd (by dsimp [M]; omega) hdvd
        omega
      have hn1 : (a.natAbs : ZMod p') ^ M = -1 :=
        (sq_eq_one_iff.mp hsquare).resolve_left hne
      have h' : (a : ZMod p') = -(a.natAbs : ZMod p') := by rw [hz, neg_neg]
      rw [h', hM.neg_pow, hn1, neg_neg]
  have hncast : (b : ZMod p') = -((d : ZMod p') * (a : ZMod p') ^ k) := by
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_pow] using congrArg (Int.cast : ℤ → ZMod p') h
  rw [hncast, ← mul_neg] at hn'
  have hn'' := mul_left_cancel₀ hd' hn'
  have hsign := congrArg (fun z : ZMod p' => z ^ M) hn''
  rw [hM.neg_pow, pow_right_comm _ n' M, pow_right_comm _ k M, hMpow, one_pow, one_pow] at hsign
  have htwo : (2 : ZMod p') = 0 := by linear_combination hsign
  have hdiv : p' ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p').mp htwo
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  dsimp [M] at hJM
  omega

private theorem exists_prime_outside (S : Finset ℕ) : ∃ p : ℕ, p.Prime ∧ p ∉ S := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  exact ⟨p, hp, fun h => by have : p ≤ S.sup id := Finset.le_sup (f := id) h; omega⟩

private theorem affine_congruences {A : Finset ℕ} {a b : ℤ} (ha : a ≠ 0)
    (hd : a + b - 1 ≠ 0) (h : IsWeaklyLocallyNilpotentAt (C a * X + C b) 1 ↑A) :
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
      (a : ZMod p) ≠ 0 ∧ ((a + b - 1 : ℤ) : ZMod p) ≠ 0 ∧
        ∃ n : ℕ, (((a + b - 1 : ℤ) : ZMod p) * (a : ZMod p) ^ n) = (b : ZMod p) := by
  refine ⟨A ∪ (a * (a + b - 1)).natAbs.primeFactors, fun p hp hpS => ?_⟩
  have hpA : p ∉ A := fun h' => hpS (Finset.mem_union_left _ h')
  have hpnd : ¬ (p : ℤ) ∣ a * (a + b - 1) := by
    intro h'
    apply hpS
    exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr h',
        Int.natAbs_ne_zero.mpr (mul_ne_zero ha hd)⟩)
  have hpna : (a : ZMod p) ≠ 0 := fun hz =>
    hpnd (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz) _)
  have hpnd' : ((a + b - 1 : ℤ) : ZMod p) ≠ 0 := fun hz =>
    hpnd (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz) _)
  obtain ⟨n, _, hn⟩ := h p hp hpA
  change (p : ℤ) ∣ ((C a * X + C b).eval)^[n] 1 at hn
  rw [eval_affine] at hn
  have he : (p : ℤ) ∣ (a + b - 1) * a ^ n - b := by
    have hval := affine_iterate_mul_sub a b 1 n
    rw [mul_one] at hval
    rw [← hval]
    exact dvd_mul_of_dvd_right hn (a - 1)
  have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr he
  push_cast at he' ⊢
  exact ⟨hpna, by push_cast at hpnd'; exact hpnd', n, sub_eq_zero.mp he'⟩

private theorem affine_nonzero_constants {A : Finset ℕ} {a b : ℤ} (ha : a ≠ 0)
    (h : IsWeaklyLocallyNilpotentAt (C a * X + C b) 1 ↑A) :
    a + b - 1 ≠ 0 ∧ b ≠ 0 := by
  have hd : a + b - 1 ≠ 0 := by
    intro hd
    have horbit (n : ℕ) : (affine a b)^[n] 1 = 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, affine, mul_one]
        omega
    obtain ⟨p, hp, hpA⟩ := exists_prime_outside A
    obtain ⟨n, _, hn⟩ := h p hp hpA
    change (p : ℤ) ∣ ((C a * X + C b).eval)^[n] 1 at hn
    rw [eval_affine, horbit] at hn
    exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hn)
  refine ⟨hd, ?_⟩
  intro hb
  obtain ⟨S, hS⟩ := affine_congruences ha hd h
  obtain ⟨p, hp, hpS⟩ := exists_prime_outside S
  let primeFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hap, hdp, n, hn⟩ := hS p hp hpS
  exact (mul_ne_zero hdp (pow_ne_zero n hap)) (by simpa [hb] using hn)

private theorem affine_shape {A : Finset ℕ} {a b : ℤ} (ha : 1 < a.natAbs)
    (h : IsWeaklyLocallyNilpotentAt (C a * X + C b) 1 ↑A)
    (hnil : ¬ IsNilpotentAt (C a * X + C b) 1) :
    b = 1 ∨ (a = -2 ∧ b = -1) := by
  have ha₀ : a ≠ 0 := by omega
  let d := a + b - 1
  obtain ⟨hd, hb⟩ := affine_nonzero_constants ha₀ h
  obtain ⟨S, hS⟩ := affine_congruences ha₀ hd h
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (show a.natAbs ≠ 1 by omega)
  let s := multiplicity q a.natAbs
  have hs : 0 < s := by
    dsimp [s]
    rw [← Nat.factorization_def _ hq]
    exact hq.factorization_pos_of_dvd (by omega) hqa
  have hqs : primeVal q a = (s : ℤ) := primeVal_eq_multiplicity _ _
  let r := primeVal q b - primeVal q d
  have hv := primeVal_proportional ha₀ hb hd S hS q hq (by rw [hqs]; exact_mod_cast hs)
  rw [hqs] at hv
  by_cases hr : 0 ≤ r
  · have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    obtain ⟨k, hk⟩ := affine_val_relation_to_powers ha hb hd hs
      (r := r.toNat) (by simpa only [hr'] using hv) S hS
    have hk' : 0 < k := by
      by_contra! hk₀
      have he : k = 0 := by omega
      rw [he, pow_zero, mul_one] at hk
      omega
    have hzero := affine_iterate_mul_sub a b 1 k
    rw [mul_one, ← hk, sub_self] at hzero
    have hz := (mul_eq_zero.mp hzero).resolve_left (by omega : a - 1 ≠ 0)
    exact (hnil ⟨k, hk', by rwa [eval_affine]⟩).elim
  · have hr' : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    have hswap : ∀ p : ℕ, p.Prime → p ∉ S →
        (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 ∧
          ∃ n : ℕ, (b : ZMod p) * (a : ZMod p) ^ n = (d : ZMod p) := by
      intro p hp hpS
      let primeFact : Fact p.Prime := ⟨hp⟩
      obtain ⟨ha', hd', n, hn⟩ := hS p hp hpS
      have hb' : (b : ZMod p) ≠ 0 := hn ▸ mul_ne_zero hd' (pow_ne_zero _ ha')
      let m := (p - 1) * (n + 1)
      have hm : n ≤ m := by
        have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ p - 1 by have := hp.two_le; omega)
        rw [Nat.one_mul] at this
        exact (Nat.le_succ n).trans this
      refine ⟨ha', hb', m - n, ?_⟩
      rw [← hn, mul_assoc, ← pow_add, Nat.add_sub_of_le hm, show m = (p - 1) * (n + 1) by rfl,
        pow_mul, ZMod.pow_card_sub_one_eq_one ha', one_pow, mul_one]
    obtain ⟨k, hk⟩ := affine_val_relation_to_powers (s := s) (r := (-r).toNat) ha hd hb hs
      (fun p hp => by rw [hr']; linear_combination -(hv p hp)) S hswap
    have ha1 : a - 1 ≠ 0 := by omega
    have hmul : b * (a ^ k - 1) = a - 1 := by linear_combination -hk
    have hsum : b * (∑ i ∈ Finset.range k, a ^ i) = 1 := by
      apply mul_right_cancel₀ ha1
      rw [mul_assoc, geom_sum_mul, one_mul]
      exact hmul
    have hbunit : b = 1 ∨ b = -1 := by
      have := Int.isUnit_iff.mp (isUnit_of_dvd_one (show b ∣ 1 from ⟨_, hsum.symm⟩))
      exact this
    rcases hbunit with h | h
    · exact Or.inl h
    · right
      refine ⟨?_, h⟩
      have he : a ^ k = 2 - a := by rw [h] at hmul; linarith
      have hk2 : 2 ≤ k := by
        by_contra! hn
        interval_cases k <;> simp at he <;> omega
      have hab : a.natAbs ^ 2 ≤ (2 - a).natAbs := by
        have := congrArg Int.natAbs he
        rw [Int.natAbs_pow] at this
        rw [← this]
        exact Nat.pow_le_pow_right (by omega) hk2
      have hab' : (2 - a).natAbs ≤ 2 + a.natAbs := by omega
      have hle : a.natAbs ≤ 2 := by nlinarith
      have ha2 : a = 2 ∨ a = -2 := by omega
      rcases ha2 with rfl | h'
      · simp at he
      · exact h'

private theorem translation_membership {A : Finset ℕ} {b : ℤ} (hb : b ≠ -1)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∈ A) :
    (X + C b : ℤ[X]).natDegree = 1 ∧ IsWeaklyLocallyNilpotentAt (X + C b) 1 ↑A ∧
      ¬ IsNilpotentAt (X + C b) 1 := by
  refine ⟨natDegree_X_add_C _, translation_criterion.mpr h, ?_⟩
  rintro ⟨n, hn, hz⟩
  change ((X + C b).eval)^[n] 1 = 0 at hz
  rw [show (X + C b : ℤ[X]) = C 1 * X + C b by simp, eval_affine,
    affine_iterate_translation] at hz
  have hneg : (n : ℤ) * (-b) = 1 := by linarith
  have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
  have hn1 := Int.eq_one_of_dvd_one hpos.le (show (n : ℤ) ∣ 1 from ⟨-b, hneg.symm⟩)
  rw [hn1, one_mul] at hneg
  omega

private theorem linear_neg_one_impossible {A : Finset ℕ} {b : ℤ}
    (h : IsWeaklyLocallyNilpotentAt (C (-1) * X + C b) 1 ↑A)
    (hnil : ¬ IsNilpotentAt (C (-1) * X + C b) 1) : False := by
  have hb : b - 1 ≠ 0 := by
    intro he
    apply hnil
    refine ⟨1, one_pos, ?_⟩
    change (C (-1) * X + C b).eval 1 = 0
    simp [show b = 1 by omega]
  obtain ⟨p, hp, hpS⟩ := exists_prime_outside (A ∪ (b - 1).natAbs.primeFactors)
  obtain ⟨n, _, hn⟩ := h p hp (fun h' => hpS (Finset.mem_union_left _ h'))
  change (p : ℤ) ∣ ((C (-1) * X + C b).eval)^[n] 1 at hn
  rw [eval_affine] at hn
  have horbit (m : ℕ) : (affine (-1 : ℤ) b)^[m] 1 = 1 ∨
      (affine (-1 : ℤ) b)^[m] 1 = b - 1 := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · right
        rw [h, affine]
        ring
      · left
        rw [h, affine]
        ring
  rcases horbit n with he | he
  · rw [he] at hn
    exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hn)
  · rw [he] at hn
    exact hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hn, Int.natAbs_ne_zero.mpr hb⟩))

@[expose] public section

/-- **Linear polynomials weakly locally nilpotent but not nilpotent at $1$.** Let $A$ be a finite
set of primes, and let $c$ range over the positive integers all of whose prime factors lie in $A$.
A polynomial $u \in \mathbb{Z}[x]$ of degree $1$ is weakly locally nilpotent at $1$ outside $A$ and
not nilpotent at $1$ if and only if $u$ is one of: $x + c$; $x - c$ with $c \ne 1$; $cx + 1$ or
$-cx + 1$ with $c \ne 1$; or $-2x - 1$, the last only when $2 \in A$.

Writing $c = q_1^{s_1} \cdots q_k^{s_k}$ with the $q_i$ the primes of $A$, the condition $c \ne 1$
is the paper's $\sum s_i \ge 1$.

Source: Sayak Sengupta, *Locally Nilpotent Polynomials over Z*, INTEGERS 24 (2024),
Article A13, Corollary 5.2. -/
public theorem linear_weaklyLocallyNilpotent_not_nilpotentAt_one (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) :
    {u : ℤ[X] | u.natDegree = 1 ∧ IsWeaklyLocallyNilpotentAt u 1 ↑A ∧
        ¬ IsNilpotentAt u 1} =
      {u | ∃ c : ℤ, (0 < c ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c → p ∈ A) ∧ u = X + C c} ∪
        {u | ∃ c : ℤ, (0 < c ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c → p ∈ A) ∧ c ≠ 1 ∧
          u = X - C c} ∪
        {u | ∃ c ε : ℤ, (0 < c ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c → p ∈ A) ∧ c ≠ 1 ∧
          (ε = 1 ∨ ε = -1) ∧ u = C (ε * c) * X + 1} ∪
        {u | 2 ∈ A ∧ u = -2 * X - 1}
    := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hdeg, hu, hnil⟩
    let a := u.coeff 1
    let b := u.coeff 0
    have ha : a ≠ 0 := by
      change u.coeff 1 ≠ 0
      rw [← hdeg, coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
      intro h
      simp [h] at hdeg
    have he : u = C a * X + C b := eq_X_add_C_of_natDegree_le_one hdeg.le
    rw [he] at hu hnil
    by_cases ha1 : a = 1
    · have he' : u = X + C b := by rw [he, ha1, C_1, one_mul]
      rw [ha1, C_1, one_mul] at hu hnil
      have hb : b ≠ -1 := by
        intro h
        apply hnil
        refine ⟨1, one_pos, ?_⟩
        change (X + C b).eval 1 = 0
        simp [h]
      have hfac := translation_criterion.mp hu
      have hb0 : b ≠ 0 := by
        intro h
        obtain ⟨p, hp, hpA⟩ := exists_prime_outside A
        exact hpA (hfac p hp (by simp [h]))
      by_cases hbpos : 0 < b
      · exact Or.inl (Or.inl (Or.inl ⟨b, ⟨hbpos, hfac⟩, he'⟩))
      · refine Or.inl (Or.inl (Or.inr ⟨-b, ⟨by omega, ?_⟩, by omega, ?_⟩))
        · exact fun p hp hd => hfac p hp (dvd_neg.mp hd)
        · simpa [sub_eq_add_neg] using he'
    by_cases ham : a = -1
    · rw [ham] at hu hnil
      exact (linear_neg_one_impossible hu hnil).elim
    have habs : 1 < a.natAbs := by omega
    rcases affine_shape habs hu hnil with hb | ⟨haa, hb⟩
    · have hf (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ a) : p ∈ A := by
        by_contra hpA
        have h := affine_slope_prime hu hp hpA hd
        rw [hb] at h
        exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
      let c : ℤ := a.natAbs
      have hc : 1 < c := by dsimp [c]; exact_mod_cast habs
      refine Or.inl (Or.inr ⟨c, if 0 < a then 1 else -1, ⟨by omega, ?_⟩,
        by omega, ?_, ?_⟩)
      · intro p hp hd
        exact hf p hp (Int.dvd_natAbs.mp hd)
      · split <;> simp
      · rw [he, hb, C_1]
        have hsign : a = (if 0 < a then 1 else -1) * c := by
          dsimp [c]
          split_ifs with hpos
          · simp [abs_of_pos hpos]
          · simp [abs_of_nonpos (le_of_not_gt hpos)]
        rw [← hsign]
    · right
      have hp : 2 ∈ A := by
        by_contra hp
        have hd := affine_slope_prime hu Nat.prime_two hp (by rw [haa]; norm_num)
        rw [hb] at hd
        norm_num at hd
      exact ⟨hp, by rw [he, haa, hb]; simp [sub_eq_add_neg]⟩
  · rintro (((⟨c, ⟨hc, hd⟩, rfl⟩ | ⟨c, ⟨hc, hd⟩, hc₁, rfl⟩) |
      ⟨c, ε, ⟨hc, hd⟩, hc₁, hε, rfl⟩) | ⟨h2, rfl⟩)
    · exact translation_membership (by omega) hd
    · rw [sub_eq_add_neg, ← C_neg]
      exact translation_membership (by omega) (fun p hp h => hd p hp (dvd_neg.mp h))
    · have ha : 1 < (ε * c).natAbs := by rcases hε with rfl | rfl <;> simp <;> omega
      have ha0 : ε * c ≠ 0 := by omega
      refine ⟨by rw [← C_1, natDegree_linear ha0], ?_⟩
      rw [← C_1]
      exact affine_with_one ha fun p hp h => hd p hp (by
        rcases hε with rfl | rfl <;> simpa using h)
    · rw [show (-2 * X - 1 : ℤ[X]) = C (-2) * X + C (-1) by simp [sub_eq_add_neg]]
      refine ⟨natDegree_linear (by decide), affine_exception ?_⟩
      intro p hp hd
      have hd' : p ∣ 2 := by exact_mod_cast (dvd_neg.mp hd)
      have he := ((Nat.dvd_prime (hA 2 h2)).mp hd').resolve_left hp.ne_one
      rwa [he]

end

end MetaMathlibExt
