/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Brun's theorem on twin-prime reciprocals

This file records the convergence of the reciprocal series over twin-prime pairs.
-/

section
namespace MathlibExt.NumberTheory.PrimeCounting.BrunTwinPrimeReciprocalsWanted

open MathlibExt.SelbergSieve

-- Definitions (checked names; none exists in Mathlib)
private def brunRho (d : ℕ) : ℕ := ((Finset.range d).filter (fun a => d ∣ a * (a + 2))).card

private noncomputable def brunNu : ArithmeticFunction ℝ :=
  ⟨fun d => (brunRho d : ℝ) / (d : ℝ), by simp⟩

@[simp] private theorem brunNu_apply (d : ℕ) : brunNu d = (brunRho d : ℝ) / (d : ℝ) := rfl

private def brunPrimes (Y : ℕ) : Finset ℕ :=
  (Finset.range (Y ^ 2 + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

private def brunP (Y : ℕ) : ℕ := ∏ p ∈ brunPrimes Y, p

private noncomputable def brunF : ℕ →* ℝ where
  toFun n := if Odd n then (2 ^ ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) else 0
  map_one' := by simp
  map_mul' := by
    intro m n
    change (if Odd (m * n) then
      (2 ^ ArithmeticFunction.cardFactors (m * n) : ℝ) / ((m * n : ℕ) : ℝ)
      else 0) =
      (if Odd m then (2 ^ ArithmeticFunction.cardFactors m : ℝ) / (m : ℝ)
        else 0) *
      (if Odd n then (2 ^ ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)
        else 0)
    by_cases hm : Odd m
    · by_cases hn : Odd n
      · have hm0 : m ≠ 0 := by
          rintro rfl
          exact Nat.not_odd_zero hm
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact Nat.not_odd_zero hn
        have hmn : Odd (m * n) := (Nat.odd_mul).mpr ⟨hm, hn⟩
        have hcard := ArithmeticFunction.cardFactors_mul hm0 hn0
        rw [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn, hcard, pow_add]
        push_cast
        field_simp
      · have hmn : ¬ Odd (m * n) := by
          rw [Nat.odd_mul]
          exact fun h => hn h.2
        rw [ite_eq_right hmn, ite_eq_right hn, mul_zero]
    · have hmn : ¬ Odd (m * n) := by
        rw [Nat.odd_mul]
        exact fun h => hm h.1
      rw [ite_eq_right hmn, ite_eq_right hm, zero_mul]

@[simp] private theorem brunF_apply (n : ℕ) : brunF n =
    if Odd n then (2 ^ ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) else 0 := rfl

private def brunTwinCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => p.Prime ∧ (p + 2).Prime)).card

private noncomputable def oddHarmonic (Y : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 Y).filter Odd, (1 : ℝ) / (a : ℝ)

-- N1 (proved): residue-class counting error at most one
private theorem card_filter_range_mod_eq_sub_div_abs_le (N d a : ℕ) (hd : 0 < d) (ha : a < d) :
  abs ((((Finset.range N).filter (fun n => n % d = a)).card : ℝ) - (N : ℝ) / (d : ℝ)) ≤ 1 := by
  have hcard := Nat.count_modEq_card N hd a
  simp only [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt ha] at hcard
  -- The residue count and the real quotient both lie between ⌊N/d⌋ and ⌊N/d⌋ + 1.
  have hlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hhi : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N / d))
  rw [hcard, Nat.cast_add, abs_sub_le_iff]
  have hδ : ((if a < N % d then 1 else 0 : ℕ) : ℝ) ≤ 1 := by split <;> simp
  have hδ₀ := Nat.cast_nonneg (α := ℝ) (if a < N % d then 1 else 0)
  constructor <;> linarith

-- N3 (proved)
private theorem brunRho_one : brunRho 1 = 1 := by decide
private theorem brunRho_le (d : ℕ) : brunRho d ≤ d := by
  unfold brunRho
  calc ((Finset.range d).filter _).card ≤ (Finset.range d).card :=
        Finset.card_filter_le _ _
    _ = d := Finset.card_range d
private theorem brunRho_pos (d : ℕ) (hd : 1 ≤ d) : 1 ≤ brunRho d := by
  unfold brunRho
  have hmem : 0 ∈ (Finset.range d).filter (fun a => d ∣ a * (a + 2)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hd, dvd_zero _⟩
  calc 1 = ({0} : Finset ℕ).card := by simp
    _ ≤ ((Finset.range d).filter _).card := Finset.card_le_card (by simpa using hmem)
private theorem brunRho_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : brunRho p = 2 := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hsub : p - 2 < p := by omega
  have hne : (0 : ℕ) ≠ p - 2 := by omega
  unfold brunRho
  have hset : (Finset.range p).filter (fun a => p ∣ a * (a + 2)) = {0, p - 2} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨halt, hdvd⟩
      rcases (hp.dvd_mul.mp hdvd) with h | h
      · have haz : a = 0 := by
          by_contra hne2
          have hpos : 0 < a := Nat.pos_of_ne_zero hne2
          have hle : p ≤ a := Nat.le_of_dvd hpos h
          omega
        exact Or.inl haz
      · have hpos2 : 0 < a + 2 := by omega
        have hle : p ≤ a + 2 := Nat.le_of_dvd hpos2 h
        have hub : a + 2 ≤ p + 1 := by omega
        have hap : a + 2 = p := by
          by_contra hne2
          have h1 : p ∣ p + 1 := by
            have htmp : a + 2 = p + 1 := by omega
            rw [← htmp]; exact h
          have hdvd1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
          have hle1 := Nat.le_of_dvd (by norm_num) hdvd1
          omega
        exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨hsub, ?_⟩
        have hpp : (p - 2) + 2 = p := by omega
        rw [hpp]
        exact dvd_mul_left p (p - 2)
  rw [hset, Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]

-- N2: multiplicativity of brunRho
private theorem brunRho_zero : brunRho 0 = 0 := by
  unfold brunRho
  simp
/-- If `k ≡ b [MOD d]`, then `d ∣ k * (k + 2)` if and only if `d ∣ b * (b + 2)`. -/
private theorem brun_dvd_mul_add_two_iff_of_modEq {k b d : ℕ} (h : k ≡ b [MOD d]) :
    d ∣ k * (k + 2) ↔ d ∣ b * (b + 2) := by
  have h2 : k + 2 ≡ b + 2 [MOD d] := Nat.ModEq.add_right 2 h
  have hmul : k * (k + 2) ≡ b * (b + 2) [MOD d] := Nat.ModEq.mul h h2
  exact Nat.ModEq.dvd_iff hmul (dvd_refl d)

private theorem brun_mod_mem_roots {d : ℕ} (hd : 0 < d) (a : ℕ) :
    a % d ∈ (Finset.range d).filter (fun b => d ∣ b * (b + 2)) ↔ d ∣ a * (a + 2) := by
  rw [Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt a hd)]
  exact brun_dvd_mul_add_two_iff_of_modEq (Nat.mod_modEq a d)

private theorem brunRho_mul_of_coprime (m n : ℕ) (h : m.Coprime n) :
    brunRho (m * n) = brunRho m * brunRho n := by
  by_cases hm : m = 0
  · simp [hm, brunRho_zero]
  by_cases hn : n = 0
  · simp [hn, brunRho_zero]
  unfold brunRho
  rw [← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a % m, a % n))
  · intro a ha
    have hdvd := (Finset.mem_filter.mp ha).2
    exact Finset.mem_product.mpr
      ⟨(brun_mod_mem_roots (Nat.pos_of_ne_zero hm) a).mpr ((dvd_mul_right m n).trans hdvd),
       (brun_mod_mem_roots (Nat.pos_of_ne_zero hn) a).mpr ((dvd_mul_left n m).trans hdvd)⟩
  · intro a ha b hb hab
    have hab' : a ≡ b [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    exact hab'.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  · rintro ⟨b, c⟩ hbc
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hbc
    obtain ⟨⟨hb, hbm⟩, ⟨hc, hcn⟩⟩ := hbc
    obtain ⟨hm', hn'⟩ := (Nat.chineseRemainder h b c).prop
    refine ⟨↑(Nat.chineseRemainder h b c), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul h b c hm hn), ?_⟩, ?_⟩
    · exact h.mul_dvd_of_dvd_of_dvd ((brun_dvd_mul_add_two_iff_of_modEq hm').mpr hbm)
        ((brun_dvd_mul_add_two_iff_of_modEq hn').mpr hcn)
    · exact Prod.ext (Nat.mod_eq_of_modEq hm' hb) (Nat.mod_eq_of_modEq hn' hc)

-- N4(a): brunNu is multiplicative
private theorem brunNu_one : brunNu 1 = 1 := by
  rw [brunNu_apply, brunRho_one]
  simp
private theorem brunNu_mult : brunNu.IsMultiplicative := by
  refine ⟨brunNu_one, ?_⟩
  intro m n h
  rw [brunNu_apply, brunNu_apply, brunNu_apply, brunRho_mul_of_coprime m n h,
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

-- N4(b): brunNu at odd prime
private theorem brunNu_odd_prime (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : brunNu p = 2 / (p : ℝ) := by
  rw [brunNu_apply, brunRho_odd_prime p hp hp2]
  norm_cast

private theorem mem_brunPrimes {Y p : ℕ} :
    p ∈ brunPrimes Y ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ Y ^ 2 := by
  rw [brunPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm, and_assoc]

-- N4(c): brunP is squarefree
private theorem brunP_squarefree (Y : ℕ) : Squarefree (brunP Y) := by
  unfold brunP
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_brunPrimes.mp hp).1 (mem_brunPrimes.mp hq).1).mpr hpq)
  · intro p hp
    exact (mem_brunPrimes.mp hp).1.prime.squarefree

-- N4(d): prime divisors of brunP
private theorem brunP_prime_dvd (Y p : ℕ) (hp : p.Prime) :
    p ∣ brunP Y ↔ (p ≠ 2 ∧ p ≤ Y ^ 2) := by
  unfold brunP
  constructor
  · intro hdiv
    rw [Prime.dvd_finsetProd_iff hp.prime] at hdiv
    obtain ⟨q, hq, hpq⟩ := hdiv
    obtain ⟨hq', hbounds⟩ := mem_brunPrimes.mp hq
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq').mp hpq]
  · intro hbounds
    exact Finset.dvd_prod_of_mem (fun p => p) (mem_brunPrimes.mpr ⟨hp, hbounds⟩)

private theorem two_div_prime_mem_Ioo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ℝ) / p ∈ Set.Ioo 0 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ⟨div_pos (by norm_num) hp0, (div_lt_one hp0).mpr ?_⟩
  exact_mod_cast lt_of_le_of_ne hp.two_le (Ne.symm hp2)

private theorem brunNu_mem_Ioo_of_prime_dvd {Y p : ℕ} (hp : p.Prime) (hd : p ∣ brunP Y) :
    brunNu p ∈ Set.Ioo 0 1 := by
  have hp2 := ((brunP_prime_dvd Y p hp).mp hd).1
  rw [brunNu_odd_prime p hp hp2]
  exact two_div_prime_mem_Ioo hp hp2

-- The sieve, now that N4(a)-(d) are available
private noncomputable def brunSieve (Y N : ℕ) : BoundingSieve where
  support := (Finset.range N).image (fun n => n * (n + 2))
  prodPrimes := brunP Y
  prodPrimes_squarefree := brunP_squarefree Y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ)
  nu := brunNu
  nu_mult := brunNu_mult
  nu_pos_of_prime := fun _ hp hd => (brunNu_mem_Ioo_of_prime_dvd hp hd).1
  nu_lt_one_of_prime := fun _ hp hd => (brunNu_mem_Ioo_of_prime_dvd hp hd).2

-- Injectivity of n ↦ n * (n + 2)
private theorem brun_support_inj :
    Function.Injective (fun n : ℕ => n * (n + 2)) := by
  apply StrictMono.injective
  intro a b hab
  have hpos : (0 : ℕ) < a + 2 := by omega
  have hbpos : (0 : ℕ) < b := by omega
  have h1 : a * (a + 2) < b * (a + 2) :=
    mul_lt_mul_of_pos_right hab hpos
  have h2 : a + 2 < b + 2 := by omega
  have h3 : b * (a + 2) < b * (b + 2) :=
    mul_lt_mul_of_pos_left h2 hbpos
  exact lt_trans h1 h3

private theorem brun_support_sum (N : ℕ) (P : ℕ → Prop) [decP : DecidablePred P] :
    (∑ d ∈ (Finset.range N).image (fun n => n * (n + 2)), if P d then (1 : ℝ) else 0) =
      (((Finset.range N).filter (fun n => P (n * (n + 2)))).card : ℝ) := by
  rw [Finset.sum_image brun_support_inj.injOn, Finset.sum_boole]

-- N4(f): siftedSum characterisation
private theorem brunSieve_siftedSum (Y N : ℕ) :
    (brunSieve Y N).siftedSum =
      (((Finset.range N).filter
        (fun n => Nat.Coprime (brunP Y) (n * (n + 2)))).card : ℝ) := by
  exact brun_support_sum N (Nat.Coprime (brunP Y))

-- N4(g): multSum characterisation
private theorem brunSieve_multSum (Y N d : ℕ) :
    (brunSieve Y N).multSum d =
      (((Finset.range N).filter
        (fun n => d ∣ n * (n + 2))).card : ℝ) := by
  exact brun_support_sum N (fun n => d ∣ n)

private theorem brunSieve_abs_rem_le (Y N d : ℕ) (hd : 1 ≤ d) :
    abs ((brunSieve Y N).rem d) ≤ (d : ℝ) := by
  set S : Finset ℕ :=
    (Finset.range N).filter (fun n => d ∣ n * (n + 2)) with hS
  set R : Finset ℕ :=
    (Finset.range d).filter (fun a => d ∣ a * (a + 2)) with hR
  have hRcard : R.card = brunRho d := rfl
  have hmaps : (↑S : Set ℕ).MapsTo (fun n => n % d) (↑R) := fun n hn =>
    (brun_mod_mem_roots hd n).mpr (Finset.mem_filter.mp hn).2
  have hcard : S.card =
      ∑ a ∈ R, (S.filter (fun n => n % d = a)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hbound : ∀ a ∈ R,
      abs ((((S.filter (fun n => n % d = a)).card : ℕ) : ℝ) -
        (N : ℝ) / (d : ℝ)) ≤ 1 := by
    intro a ha
    have hfiber : S.filter (fun n => n % d = a) =
        (Finset.range N).filter (fun n => n % d = a) := by
      ext n
      simp only [hS, Finset.mem_filter]
      constructor
      · exact fun ⟨⟨hn, _⟩, heq⟩ => ⟨hn, heq⟩
      · rintro ⟨hn, heq⟩
        exact ⟨⟨hn, (brun_mod_mem_roots hd n).mp (heq.symm ▸ ha)⟩, heq⟩
    rw [hfiber]
    exact card_filter_range_mod_eq_sub_div_abs_le N d a hd
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hmult : (brunSieve Y N).multSum d = (S.card : ℝ) := by
    rw [brunSieve_multSum Y N d, hS]
  have hnu : (brunSieve Y N).nu d = (R.card : ℝ) / (d : ℝ) := by
    change brunNu d = _
    rw [brunNu_apply, hRcard]
  have htotal : (brunSieve Y N).totalMass = (N : ℝ) := rfl
  have hsum_eq : ∑ a ∈ R, (N : ℝ) / (d : ℝ) =
      (R.card : ℝ) / (d : ℝ) * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrem_eq : (brunSieve Y N).rem d =
      ∑ a ∈ R, ((((S.filter (fun n => n % d = a)).card : ℕ) : ℝ) -
        (N : ℝ) / (d : ℝ)) := by
    unfold BoundingSieve.rem
    rw [hmult, hnu, htotal, hcard, Nat.cast_sum, ← hsum_eq,
      ← Finset.sum_sub_distrib]
  calc abs ((brunSieve Y N).rem d)
      = abs (∑ a ∈ R, ((((S.filter
          (fun n => n % d = a)).card : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))) := by
        rw [hrem_eq]
    _ ≤ ∑ a ∈ R, abs ((((S.filter
          (fun n => n % d = a)).card : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ R, (1 : ℝ) := Finset.sum_le_sum hbound
    _ = (R.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (d : ℝ) := by
        rw [hRcard]
        exact_mod_cast brunRho_le d
-- N6 helpers: brunF at primes and nonnegativity
private theorem brunF_nonneg (n : ℕ) : 0 ≤ brunF n := by
  rw [brunF_apply]
  by_cases h : Odd n
  · rw [ite_eq_left h]
    apply div_nonneg _ (Nat.cast_nonneg n)
    norm_cast
    positivity
  · rw [ite_eq_right h]
private theorem brunF_odd_prime (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : brunF p = 2 / (p : ℝ) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [brunF_apply, ite_eq_left hodd,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_cast
private theorem brunF_two : brunF 2 = 0 := by
  rw [brunF_apply, ite_eq_right (by decide : ¬ Odd 2)]
-- N6(a): norm bound at primes
private theorem brunF_norm_prime (p : ℕ) (hp : p.Prime) :
    ‖brunF p‖ < 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [brunF_two, norm_zero]
    norm_num
  · have h := two_div_prime_mem_Ioo hp hp2
    rw [brunF_odd_prime p hp hp2, Real.norm_eq_abs, abs_of_pos h.1]
    exact h.2
-- N6(b): nu agrees with brunF on divisors of P
private theorem brunSieve_nu_eq_brunF (Y N l : ℕ)
    (hl : l ∣ brunP Y) : (brunSieve Y N).nu l = brunF l := by
  have hdvd : l ∣ (brunSieve Y N).prodPrimes := hl
  have hprod := BoundingSieve.prod_primeFactors_nu
    (s := brunSieve Y N) (d := l) hdvd
  have hsq : Squarefree l :=
    BoundingSieve.squarefree_of_dvd_prodPrimes
      (s := brunSieve Y N) hdvd
  have hback : ∏ p ∈ l.primeFactors, p = l :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hterm : ∀ p ∈ l.primeFactors,
      (brunSieve Y N).nu p = brunF p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpl : p ∣ l := Nat.dvd_of_mem_primeFactors hp
    have hpP : p ∣ brunP Y := dvd_trans hpl hl
    have hchar := (brunP_prime_dvd Y p hpp).mp hpP
    obtain ⟨hp2, -⟩ := hchar
    have hnu : (brunSieve Y N).nu p = 2 / (p : ℝ) := by
      change brunNu p = _
      exact brunNu_odd_prime p hpp hp2
    rw [hnu, brunF_odd_prime p hpp hp2]
  have hmap : brunF (∏ p ∈ l.primeFactors, p) =
      ∏ p ∈ l.primeFactors, brunF p := map_prod brunF _ _
  have hnu_eq : (brunSieve Y N).nu l =
      ∏ p ∈ l.primeFactors, brunF p := by
    rw [← hprod]
    exact Finset.prod_congr rfl hterm
  rw [hback] at hmap
  rw [hnu_eq, ← hmap]
-- N6(c): fiber sum bound via Euler product
private theorem brunSieve_fiber_le (Y N l : ℕ) (hl : l ∣ brunP Y)
    (T : Finset ℕ)
    (hT : ∀ m ∈ T, m ∈ Nat.factoredNumbers l.primeFactors) :
    ∑ m ∈ T, brunF (l * m) ≤ (brunSieve Y N).selbergTerms l := by
  have hdvd : l ∣ (brunSieve Y N).prodPrimes := hl
  have hsel : (brunSieve Y N).selbergTerms l =
      brunF l * ∏ p ∈ l.primeFactors, (1 - brunF p)⁻¹ := by
    rw [BoundingSieve.selbergTerms_apply]
    have hnu_l : (brunSieve Y N).nu l = brunF l :=
      brunSieve_nu_eq_brunF Y N l hl
    have hnu_p : ∀ p ∈ l.primeFactors,
        (brunSieve Y N).nu p = brunF p := by
      intro p hp
      have hpl : p ∣ l := Nat.dvd_of_mem_primeFactors hp
      exact brunSieve_nu_eq_brunF Y N p (dvd_trans hpl hl)
    rw [hnu_l]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [hnu_p p hp]
  have heuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := brunF) (fun {p} hp => brunF_norm_prime p hp) l.primeFactors
  obtain ⟨-, hhas⟩ := heuler
  have hfilter : l.primeFactors.filter (fun p => p.Prime) =
      l.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [hfilter] at hhas
  have hsub_le : ∑ m ∈ Finset.subtype
        (fun m => m ∈ Nat.factoredNumbers l.primeFactors) T,
        brunF (↑m : ℕ) ≤ ∏ p ∈ l.primeFactors, (1 - brunF p)⁻¹ := by
    exact sum_le_hasSum _ (fun i _ => brunF_nonneg ↑i) hhas
  have hsub_eq : ∑ m ∈ Finset.subtype
        (fun m => m ∈ Nat.factoredNumbers l.primeFactors) T,
        brunF (↑m : ℕ) = ∑ m ∈ T, brunF m :=
    Finset.sum_subtype_of_mem brunF hT
  have hF_nonneg : 0 ≤ brunF l := brunF_nonneg l
  calc ∑ m ∈ T, brunF (l * m)
      = ∑ m ∈ T, brunF l * brunF m := by
        apply Finset.sum_congr rfl
        intro m _
        exact map_mul brunF l m
    _ = brunF l * ∑ m ∈ T, brunF m := by rw [Finset.mul_sum]
    _ ≤ brunF l * ∏ p ∈ l.primeFactors, (1 - brunF p)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hF_nonneg
        rw [← hsub_eq]
        exact hsub_le
    _ = (brunSieve Y N).selbergTerms l := hsel.symm
private theorem brunP_ne_zero (Y : ℕ) : brunP Y ≠ 0 := by
  exact (brunP_squarefree Y).ne_zero
private theorem sieveLevelSum_brunSieve_ge (Y N : ℕ) (_ : 1 ≤ Y) :
    (∑ n ∈ (Finset.Icc 1 (Y ^ 2)).filter Odd, brunF n) ≤
      levelSum (brunSieve Y N) (Y ^ 2) := by
  set B : Finset ℕ := (Finset.Icc 1 (Y ^ 2)).filter Odd with hB
  set L : Finset ℕ := levelSet (brunSieve Y N) (Y ^ 2) with hL
  have hP0 : brunP Y ≠ 0 := brunP_ne_zero Y
  have hP0' : (brunSieve Y N).prodPrimes ≠ 0 := hP0
  have hmaps : ∀ n ∈ B, (∏ p ∈ n.primeFactors, p) ∈ L := by
    intro n hn
    simp only [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1n, h2n⟩, hoddn⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hrdvd : (∏ p ∈ n.primeFactors, p) ∣ n :=
      Nat.prod_primeFactors_dvd n
    have hrle : (∏ p ∈ n.primeFactors, p) ≤ Y ^ 2 :=
      le_trans (Nat.le_of_dvd hnpos hrdvd) h2n
    have hsub : n.primeFactors ⊆ brunPrimes Y := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact (by decide : ¬ Odd 2) (hoddn.of_dvd_nat hpdvd)
      have hple : p ≤ Y ^ 2 :=
        le_trans (Nat.le_of_dvd hnpos hpdvd) h2n
      exact mem_brunPrimes.mpr ⟨hpp, hp2, hple⟩
    have hrP : (∏ p ∈ n.primeFactors, p) ∣ brunP Y := by
      unfold brunP
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    simp only [hL, levelSet, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hrP, hP0'⟩, hrle⟩
  have hfib : (∑ n ∈ B, brunF n) =
      ∑ l ∈ L, ∑ n ∈ B.filter
        (fun n => (∏ p ∈ n.primeFactors, p) = l), brunF n := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hfib]
  unfold levelSum
  rw [← hL]
  apply Finset.sum_le_sum
  intro l hl
  simp only [hL, levelSet, Finset.mem_filter,
    Nat.mem_divisors] at hl
  obtain ⟨⟨hlP, -⟩, -⟩ := hl
  have hlY : l ∣ brunP Y := hlP
  -- Fiber and image
  set F : Finset ℕ :=
    B.filter (fun n => (∏ p ∈ n.primeFactors, p) = l) with hF
  set T : Finset ℕ := F.image (fun n => n / l) with hT
  have hldvd : ∀ n ∈ F, l ∣ n := by
    intro n hn
    rw [← (Finset.mem_filter.mp hn).2]
    exact Nat.prod_primeFactors_dvd n
  have hmem_T : ∀ m ∈ T, m ∈ Nat.factoredNumbers l.primeFactors := by
    intro m hm
    simp only [hT, Finset.mem_image] at hm
    obtain ⟨n, hnF, rfl⟩ := hm
    have hln := hldvd n hnF
    simp only [hF, hB, Finset.mem_filter, Finset.mem_Icc] at hnF
    obtain ⟨⟨⟨h1n, -⟩, -⟩, hrn⟩ := hnF
    have hn0 : n ≠ 0 := by omega
    have hprime_eq : n.primeFactors = l.primeFactors := by
      have h1 : (∏ p ∈ n.primeFactors, p).primeFactors =
          n.primeFactors := Nat.primeFactors_prod
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [hrn] at h1
      exact h1.symm
    have hn_fact : n ∈ Nat.factoredNumbers l.primeFactors := by
      apply Nat.mem_factoredNumbers_of_primeFactors_subset hn0
      rw [← hprime_eq]
    exact Nat.mem_factoredNumbers_of_dvd hn_fact (Nat.div_dvd_of_dvd hln)
  have hsum_eq : (∑ n ∈ F, brunF n) =
      ∑ m ∈ T, brunF (l * m) := by
    have hinv : Set.LeftInvOn (fun m => l * m) (fun n => n / l) (↑F : Set ℕ) :=
      fun n hn => Nat.mul_div_cancel' (hldvd n hn)
    rw [hT, Finset.sum_image hinv.injOn]
    exact Finset.sum_congr rfl fun n hn => congrArg brunF (hinv hn).symm
  rw [hsum_eq]
  exact brunSieve_fiber_le Y N l hlY T hmem_T
private theorem brun_divisors_card_le (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors n := by
  have h1 : n.divisors.card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn
  have h2 : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    unfold Finsupp.sum
    rw [Nat.support_factorization]
  have h3 : (2 ^ ArithmeticFunction.cardFactors n : ℕ) =
      ∏ p ∈ n.primeFactors, 2 ^ (n.factorization p) := by
    rw [h2, Finset.prod_pow_eq_pow_sum]
  rw [h1, h3]
  apply Finset.prod_le_prod
  intro p _
  exact Nat.lt_two_pow_self
private theorem sq_oddHarmonic_le_sum_brunF (Y : ℕ) :
    (oddHarmonic Y) ^ 2 ≤ ∑ n ∈ (Finset.Icc 1 (Y ^ 2)).filter Odd, brunF n := by
  set A : Finset ℕ := (Finset.Icc 1 Y).filter Odd with hA
  set B : Finset ℕ := (Finset.Icc 1 (Y ^ 2)).filter Odd with hB
  have hodd : ∀ n : ℕ, n ∈ B → Odd n := by
    intro n hn
    simp only [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.2
  have hBpos : ∀ n : ℕ, n ∈ B → 0 < n := by
    intro n hn
    simp only [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  -- MapsTo for products
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ B := by
    intro p hp
    simp only [hA, Finset.mem_product, Finset.mem_filter,
      Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h1a, h2a⟩, hoda⟩, ⟨⟨h1b, h2b⟩, hodb⟩⟩ := hp
    simp only [hB, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hoda.mul hodb⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · calc p.1 * p.2 ≤ Y * Y := Nat.mul_le_mul h2a h2b
        _ = Y ^ 2 := by ring
  -- Square as double sum
  have hsq : (oddHarmonic Y) ^ 2 =
      ∑ p ∈ A ×ˢ A, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
    unfold oddHarmonic
    rw [hA] at *
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  -- Each term equals 1/(a*b)
  have hterm : ∀ p : ℕ × ℕ, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) =
      (1 : ℝ) / (((p.1 * p.2 : ℕ)) : ℝ) := by
    intro p
    rw [div_mul_div_comm, mul_one]
    congr 1
    push_cast
    ring
  rw [hsq]
  simp_rw [hterm]
  -- Fiberwise
  have hfib : (∑ p ∈ A ×ˢ A, (1 : ℝ) / (((p.1 * p.2 : ℕ)) : ℝ)) =
      ∑ n ∈ B, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / (((p.1 * p.2 : ℕ)) : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hfib]
  apply Finset.sum_le_sum
  intro n hn
  have hnodd : Odd n := hodd n hn
  have hn0 : n ≠ 0 := ne_of_gt (hBpos n hn)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hBpos n hn
  -- Fiber sum equals card / n
  have hfiber_eq : (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / (((p.1 * p.2 : ℕ)) : ℝ)) =
      (((A ×ˢ A).filter (fun p => p.1 * p.2 = n)).card : ℝ) / (n : ℝ) := by
    have h1 : ∀ p ∈ (A ×ˢ A).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / (((p.1 * p.2 : ℕ)) : ℝ) = (1 : ℝ) / (n : ℝ) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨-, hpn⟩ := hp
      rw [hpn]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hfiber_eq]
  have hbrun : brunF n = ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ) /
      (n : ℝ) := by
    rw [brunF_apply, ite_eq_left hnodd]
    congr 1
    norm_cast
  rw [hbrun]
  -- Card bounds
  have hcard_le : ((A ×ˢ A).filter
      (fun p => p.1 * p.2 = n)).card ≤ n.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product] at hp
      obtain ⟨⟨hpa, _⟩, hpn⟩ := hp
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨⟨p.2, hpn.symm⟩, hn0⟩
    · intro p1 hp1 p2 hp2 heq
      have heq' : p1.1 = p2.1 := heq
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product] at hp1 hp2
      obtain ⟨⟨hpa1, _⟩, hpn1⟩ := hp1
      obtain ⟨⟨hpa2, _⟩, hpn2⟩ := hp2
      simp only [hA, Finset.mem_filter, Finset.mem_Icc] at hpa1 hpa2
      obtain ⟨⟨h1a1, -⟩, -⟩ := hpa1
      have ha0 : p1.1 ≠ 0 := by omega
      have hb_eq : p1.2 = p2.2 := by
        have h1 : p1.1 * p1.2 = p1.1 * p2.2 := by
          rw [hpn1, heq', hpn2]
        exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) h1
      exact Prod.ext heq' hb_eq
  have hdiv_le : n.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors n :=
    brun_divisors_card_le n hn0
  have hle : (((A ×ˢ A).filter
      (fun p => p.1 * p.2 = n)).card : ℝ) ≤
      ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ) := by
    exact_mod_cast le_trans hcard_le hdiv_le
  exact div_le_div_of_nonneg_right hle (le_of_lt hnR)
private theorem log_add_one_le_two_mul_oddHarmonic (Y : ℕ) :
    Real.log ((Y : ℝ) + 1) ≤ 2 * oddHarmonic Y := by
  have hlog : Real.log ((Y : ℝ) + 1) ≤ ((harmonic Y : ℚ) : ℝ) := by
    have h := log_add_one_le_harmonic Y
    push_cast at h
    exact h
  have hcast : ((harmonic Y : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 Y, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    congr 1
    ext i
    simp
  rw [hcast] at hlog
  have hsplit : ∑ i ∈ Finset.Icc 1 Y, (1 : ℝ) / (i : ℝ) =
      (∑ i ∈ (Finset.Icc 1 Y).filter Odd, (1 : ℝ) / (i : ℝ)) +
      (∑ i ∈ (Finset.Icc 1 Y).filter (fun i => ¬ Odd i), (1 : ℝ) / (i : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ Odd]
  have hge2 : ∀ i : ℕ, i ∈ (Finset.Icc 1 Y).filter (fun i => ¬ Odd i) → 2 ≤ i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨h1, h2⟩, hodd⟩ := hi
    by_contra hc
    push Not at hc
    have : i = 1 := by omega
    subst this
    simp at hodd
  have heven_le : ∑ i ∈ (Finset.Icc 1 Y).filter (fun i => ¬ Odd i), (1 : ℝ) / (i : ℝ) ≤
      ∑ i ∈ (Finset.Icc 1 Y).filter Odd, (1 : ℝ) / (i : ℝ) := by
    have himg : Finset.image (fun i => i - 1) ((Finset.Icc 1 Y).filter (fun i => ¬ Odd i)) ⊆
        (Finset.Icc 1 Y).filter Odd := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      obtain ⟨i, ⟨⟨h1i, h2i⟩, hiodd⟩, rfl⟩ := hx
      have hi2 := hge2 i (by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h1i, h2i⟩, hiodd⟩)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heven : Even i := Nat.not_odd_iff_even.mp hiodd
      obtain ⟨k, hk⟩ := heven
      use k - 1
      omega
    calc ∑ i ∈ (Finset.Icc 1 Y).filter (fun i => ¬ Odd i), (1 : ℝ) / (i : ℝ)
        ≤ ∑ i ∈ (Finset.Icc 1 Y).filter (fun i => ¬ Odd i), (1 : ℝ) / ((i - 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi2 := hge2 i hi
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi
          have hle : (i - 1 : ℕ) ≤ i := Nat.sub_le _ _
          have hpos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by
            have : 1 ≤ i - 1 := by omega
            exact_mod_cast this
          apply one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
      _ = ∑ i ∈ Finset.image (fun i => i - 1) ((Finset.Icc 1 Y).filter (fun i => ¬ Odd i)),
            (1 : ℝ) / ((i : ℕ) : ℝ) := by
          rw [Finset.sum_image (by
            intro a ha b hb hab
            have ha2 := hge2 a ha
            have hb2 := hge2 b hb
            simp only at hab
            omega)]
      _ ≤ ∑ i ∈ (Finset.Icc 1 Y).filter Odd, (1 : ℝ) / (i : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg himg
          intro i _ _
          positivity
  change Real.log ((Y : ℝ) + 1) ≤
    2 * (∑ a ∈ (Finset.Icc 1 Y).filter Odd, (1 : ℝ) / (a : ℝ))
  linarith
open ArithmeticFunction in
private theorem summable_of_sum_Ico_pow_le (f c : ℕ → ℝ) (B : ℕ) (hB : 2 ≤ B)
    (hf : ∀ n, 0 ≤ f n) (hc : Summable c)
    (hblock : ∀ j, ∑ n ∈ Finset.Ico (B ^ j) (B ^ (j + 1)), f n ≤ c j) :
    Summable f := by
  have hBpos : 0 < B := by omega
  have hB1 : 1 < B := by omega
  have hc_nonneg : ∀ j, 0 ≤ c j := by
    intro j
    calc 0 ≤ ∑ n ∈ Finset.Ico (B ^ j) (B ^ (j + 1)), f n :=
          Finset.sum_nonneg (fun n _ => hf n)
      _ ≤ c j := hblock j
  have hrange : ∀ n, ∑ i ∈ Finset.range (B ^ n), f i =
      f 0 + ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Ico (B ^ j) (B ^ (j + 1)), f k) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hle : B ^ n ≤ B ^ (n + 1) := Nat.pow_le_pow_right hBpos (Nat.le_succ n)
      have hsplit := Finset.sum_range_add_sum_Ico f hle
      rw [ih] at hsplit
      rw [Finset.sum_range_succ]
      linarith
  refine summable_of_sum_range_le hf (c := f 0 + ∑' j, c j) ?_
  intro n
  have hlt : n < B ^ n := Nat.lt_pow_self hB1
  have hsub : Finset.range n ⊆ Finset.range (B ^ n) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have hle1 : ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range (B ^ n), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
  have hR := hrange n
  have hle2 : ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Ico (B ^ j) (B ^ (j + 1)), f k) ≤
      ∑ j ∈ Finset.range n, c j := Finset.sum_le_sum (fun j _ => hblock j)
  have hle3 : ∑ j ∈ Finset.range n, c j ≤ ∑' j, c j := by
    apply Summable.sum_le_tsum
    · intro i _
      exact hc_nonneg i
    · exact hc
  linarith

private theorem sq_le_four_mul_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ 2 * y) :
    x ^ 2 ≤ 4 * y ^ 2 := by
  calc x ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hx h 2
    _ = 4 * y ^ 2 := by ring

private theorem brunTwinCount_le (Y N : ℕ) (hY : 1 ≤ Y) :
    (brunTwinCount N : ℝ) ≤ (Y : ℝ) ^ 2 + 1 +
      4 * (N : ℝ) / (Real.log ((Y : ℝ) + 1)) ^ 2 + (Y : ℝ) ^ 24 := by
  have hP0 : brunP Y ≠ 0 := brunP_ne_zero Y
  -- (i) Split twins
  set T : Finset ℕ :=
    (Finset.range N).filter (fun p => p.Prime ∧ (p + 2).Prime) with hT
  have hTcard : T.card = brunTwinCount N := rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := T) (fun p => p ≤ Y ^ 2)
  -- Small twins ≤ Y^2+1
  have hsmall_le : ((T.filter (fun p => p ≤ Y ^ 2)).card : ℝ) ≤
      (Y : ℝ) ^ 2 + 1 := by
    have hsub : T.filter (fun p => p ≤ Y ^ 2) ⊆
        Finset.range (Y ^ 2 + 1) := by
      intro p hp
      simp only [hT, Finset.mem_filter, Finset.mem_range] at hp ⊢
      obtain ⟨⟨-, -⟩, hle⟩ := hp
      exact Nat.lt_succ_iff.mpr hle
    calc ((T.filter (fun p => p ≤ Y ^ 2)).card : ℝ)
        ≤ ((Finset.range (Y ^ 2 + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (Y : ℝ) ^ 2 + 1 := by
          rw [Finset.card_range]
          push_cast
          ring
  -- Large twins are sifted
  have hlarge_sub : T.filter (fun p => ¬ p ≤ Y ^ 2) ⊆
      (Finset.range N).filter
        (fun n => Nat.Coprime (brunP Y) (n * (n + 2))) := by
    intro p hp
    simp only [hT, Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hmem, hpp, hp2⟩, hle⟩ := hp
    have hge : Y ^ 2 + 1 ≤ p := by omega
    refine ⟨hmem, ?_⟩
    apply Nat.coprime_of_dvd
    intro q hq hqP hqdiv
    have hchar := (brunP_prime_dvd Y q hq).mp hqP
    obtain ⟨hq2, hqle⟩ := hchar
    rcases (hq.dvd_mul.mp hqdiv) with h | h
    · have heq : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hpp).mp h
      omega
    · have heq : q = p + 2 :=
        (Nat.prime_dvd_prime_iff_eq hq hp2).mp h
      omega
  have hlarge_le : ((T.filter (fun p => ¬ p ≤ Y ^ 2)).card : ℝ) ≤
      (brunSieve Y N).siftedSum := by
    rw [brunSieve_siftedSum]
    exact_mod_cast Finset.card_le_card hlarge_sub
  have hcount : (brunTwinCount N : ℝ) ≤ (Y : ℝ) ^ 2 + 1 +
      (brunSieve Y N).siftedSum := by
    have h1 : (T.card : ℝ) = ((T.filter (fun p => p ≤ Y ^ 2)).card : ℝ) +
        ((T.filter (fun p => ¬ p ≤ Y ^ 2)).card : ℝ) := by
      have h := hsplit
      -- hsplit : (filter p).card + (filter ¬p).card = T.card. Need cast.
      have hcast : (((T.filter (fun p => p ≤ Y ^ 2)).card +
          (T.filter (fun p => ¬ p ≤ Y ^ 2)).card : ℕ) : ℝ) =
          (T.card : ℝ) := by exact_mod_cast h
      push_cast at hcast
      linarith [hcast]
    rw [hTcard] at h1
    linarith [h1, hsmall_le, hlarge_le]
  -- (ii) Selberg bound
  have hR1 : 1 ≤ Y ^ 2 := by
    have h := Nat.pow_le_pow_left hY 2
    simpa using h
  have hupper := BoundingSieve.upperMoebius_lambdaSquared
    (levelWeights (brunSieve Y N) (Y ^ 2))
    (levelWeights_one (brunSieve Y N) (Y ^ 2) hR1)
  have hsieve := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := brunSieve Y N)
    (BoundingSieve.lambdaSquared (levelWeights (brunSieve Y N) (Y ^ 2)))
    hupper
  have hmain := levelWeights_mainSum (brunSieve Y N) (Y ^ 2) hR1
  have hν : ∀ d : ℕ, d ∣ (brunSieve Y N).prodPrimes →
      1 ≤ (d : ℝ) * (brunSieve Y N).nu d := by
    intro d hdvd
    have hd0 := ne_zero_of_dvd_ne_zero hP0 hdvd
    change 1 ≤ (d : ℝ) * brunNu d
    rw [brunNu_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)]
    exact_mod_cast brunRho_pos d (Nat.pos_of_ne_zero hd0)
  have hrem' : ∀ d : ℕ, d ∣ (brunSieve Y N).prodPrimes →
      |(brunSieve Y N).rem d| ≤ (d : ℝ) := by
    intro d hdvd
    exact brunSieve_abs_rem_le Y N d (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hP0))
  have herr := levelWeights_errSum_le (brunSieve Y N) (Y ^ 2)
    hR1 hν hrem'
  -- totalMass = N
  have htotal : (brunSieve Y N).totalMass = (N : ℝ) := rfl
  rw [htotal, hmain] at hsieve
  -- errSum ≤ Y^24
  have herr24 : (brunSieve Y N).errSum
      (BoundingSieve.lambdaSquared
        (levelWeights (brunSieve Y N) (Y ^ 2))) ≤
      (Y : ℝ) ^ 24 := by
    calc (brunSieve Y N).errSum _ ≤ ((Y ^ 2 : ℕ) : ℝ) ^ 12 := herr
      _ = (Y : ℝ) ^ 24 := by
          push_cast
          ring
  -- (iii) G lower bound
  have hlog_pos : 0 < Real.log ((Y : ℝ) + 1) := by
    apply Real.log_pos
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((Y : ℝ) + 1) := le_of_lt hlog_pos
  have h9 := log_add_one_le_two_mul_oddHarmonic Y
  have h8 := sq_oddHarmonic_le_sum_brunF Y
  have h7 := sieveLevelSum_brunSieve_ge Y N hY
  have hGpos : 0 < levelSum (brunSieve Y N) (Y ^ 2) := by
    have h1 := levelSum_ge_one (brunSieve Y N) (Y ^ 2) hR1
    linarith
  have hsq_le : (Real.log ((Y : ℝ) + 1)) ^ 2 ≤
      4 * levelSum (brunSieve Y N) (Y ^ 2) := by
    exact (sq_le_four_mul_sq hlog_nonneg h9).trans
      (mul_le_mul_of_nonneg_left (h8.trans h7) (by norm_num))
  -- (iv) N/G ≤ 4N/log^2
  have hNdiv : (N : ℝ) * (1 / levelSum (brunSieve Y N) (Y ^ 2)) ≤
      4 * (N : ℝ) / (Real.log ((Y : ℝ) + 1)) ^ 2 := by
    have hlog2pos : 0 < (Real.log ((Y : ℝ) + 1)) ^ 2 := by positivity
    have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [mul_one_div, div_le_div_iff₀ hGpos hlog2pos]
    have h1 : (N : ℝ) * (Real.log ((Y : ℝ) + 1)) ^ 2 ≤
        (N : ℝ) * (4 * levelSum (brunSieve Y N) (Y ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq_le hNnonneg
    have h2 : (N : ℝ) * (4 * levelSum (brunSieve Y N) (Y ^ 2)) =
        4 * (N : ℝ) * levelSum (brunSieve Y N) (Y ^ 2) := by ring
    rw [h2] at h1
    exact h1
  linarith [hcount, hsieve, herr24, hNdiv]

-- N15 helper: log inequality  (j+1)*log 2 ≤ 2*log (2^j+1)
private theorem brun_log_mul_le (j : ℕ) :
    (((j + 1 : ℕ) : ℝ)) * Real.log 2 ≤ 2 * Real.log ((((2 ^ j : ℕ)) : ℝ) + 1) := by
  have htpos : (0 : ℝ) < ((((2 ^ j : ℕ)) : ℝ)) := by
    have h : (0 : ℕ) < 2 ^ j := Nat.pow_pos (by norm_num)
    exact_mod_cast h
  have ht1pos : (0 : ℝ) < ((((2 ^ j : ℕ)) : ℝ) + 1) := by linarith
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hcast : ((((2 ^ j : ℕ)) : ℝ)) = (2 : ℝ) ^ j := by
    push_cast
    ring
  have hsq_ge : (2 : ℝ) ^ (j + 1) ≤ ((((2 ^ j : ℕ)) : ℝ) + 1) ^ 2 := by
    rw [hcast]
    have hpow_succ : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    rw [hpow_succ]
    have hsq : ((2 : ℝ) ^ j + 1) ^ 2 = ((2 : ℝ) ^ j) ^ 2 + 2 * (2 : ℝ) ^ j + 1 := by
      ring
    rw [hsq]
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 + 1 := by positivity
    linarith
  have hlog := Real.log_le_log hpowpos hsq_ge
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  exact hlog

/-- For `a < 32` and every `j`, `2^(a*j) / 2^(32*j) ≤ (1/2)^j` in `ℝ`. -/
private theorem brun_pow_div_le (a j : ℕ) (ha : a < 32) :
    (2 : ℝ) ^ (a * j) / (2 : ℝ) ^ (32 * j) ≤ (1 / 2 : ℝ) ^ j := by
  have hRHS : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by
    rw [div_pow, one_pow]
  rw [hRHS]
  have hpos32 : (0 : ℝ) < (2 : ℝ) ^ (32 * j) := by positivity
  have hposj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [div_le_div_iff₀ hpos32 hposj]
  rw [one_mul, ← pow_add]
  have hexp : a * j + j ≤ 32 * j := by nlinarith
  exact pow_le_pow_right₀ (by norm_num) hexp

-- N15 helper: 2^(24j)/2^(32j) ≤ (1/2)^j
private theorem brun_pow24_div_le (j : ℕ) :
    (2 : ℝ) ^ (24 * j) / (2 : ℝ) ^ (32 * j) ≤ (1 / 2 : ℝ) ^ j :=
  brun_pow_div_le 24 j (by norm_num)

-- N15 helper: (2^(2j)+1)/2^(32j) ≤ 2*(1/2)^j
private theorem brun_pow2_add_one_div_le (j : ℕ) :
    ((2 : ℝ) ^ (2 * j) + 1) / (2 : ℝ) ^ (32 * j) ≤ 2 * ((1 / 2 : ℝ) ^ j) := by
  have h1 : (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (32 * j) ≤ (1 / 2 : ℝ) ^ j :=
    brun_pow_div_le 2 j (by norm_num)
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (32 * j) ≤ (1 / 2 : ℝ) ^ j := by
    have h0 := brun_pow_div_le 0 j (by norm_num)
    rwa [zero_mul, pow_zero] at h0
  have hadd : ((2 : ℝ) ^ (2 * j) + 1) / (2 : ℝ) ^ (32 * j) =
      (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (32 * j) + 1 / (2 : ℝ) ^ (32 * j) := by
    rw [add_div]
  rw [hadd]
  have hsum : (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (32 * j) + 1 / (2 : ℝ) ^ (32 * j) ≤
      (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ j := add_le_add h1 h2
  linarith [hsum]

-- N15 helper: cast of Y^2 to real power
private theorem brun_cast_Y_sq (j : ℕ) :
    ((((2 ^ j : ℕ)) : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * j) := by
  push_cast
  rw [pow_mul']

-- N15 helper: cast of Y^24 to real power
private theorem brun_cast_Y_pow24 (j : ℕ) :
    ((((2 ^ j : ℕ)) : ℝ)) ^ 24 = (2 : ℝ) ^ (24 * j) := by
  push_cast
  rw [pow_mul']

-- N15 helper: cast of B^j to real power
private theorem brun_cast_Bj (j : ℕ) :
    (((((2 ^ 32 : ℕ) ^ j : ℕ)) : ℝ)) = (2 : ℝ) ^ (32 * j) := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

/-- **Brun's theorem on twin primes.** The series
$\sum_{p} \left(\frac{1}{p} + \frac{1}{p + 2}\right)$, taken over all primes $p$ such that
$p + 2$ is also prime, converges in $\mathbb{R}$.

Each twin-prime pair $(p, p + 2)$ is indexed by its smaller member, so a prime lying in two
pairs, such as $5$ in $(3, 5)$ and $(5, 7)$, is counted once for each pair. The statement holds
trivially if there are only finitely many twin-prime pairs.

Proves `Wanted` entry `brun_twin_prime_reciprocal_series_summable`.

Source: Alexei Kourbatov and Marek Wolf, "On the First Occurrences of Gaps
Between Primes in a Residue Class," Journal of Integer Sequences 23 (2020),
`https://cs.uwaterloo.ca/journals/JIS/VOL23/Wolf/wolf2.tex`, lines 684–705;
live and bundled source SHA-256
`f19705a8cece7b19aea01b0669774f24e42d49f9a262ff1c6ea0b4e6644e6d64` and exact
cited span SHA-256
`dd71eb411be0ec74f9b3599bfdc17309c68109e03167163b629ab5949415e8da`.
Corroboration: Prapanpong Pongsriiam and Kota Saito, "Palindromes and
Antipalindromes in Short Intervals," Journal of Integer Sequences 26 (2023),
`https://cs.uwaterloo.ca/journals/JIS/VOL26/Saito/saito1.tex`, lines 205–210;
live and bundled source SHA-256
`0c721e5603affcd1b7a1dfeb67dcc79ef6a28132308cb081a1ee39c12515fabc` and exact
cited span SHA-256
`b28ebf74254fb808313c73f910a0f7978dbae8e6987027c94e6924a6d81cc47f`.
The sources attribute the theorem to V. Brun's 1919 paper on convergence or
finiteness of the reciprocal twin-prime series.
-/
theorem brun_twin_prime_reciprocal_series_summable :
    Summable (fun p : ℕ =>
      if p.Prime ∧ (p + 2).Prime then
        (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)
      else 0) := by
  set B : ℕ := (2 ^ 32 : ℕ) with hBdef
  have hB2 : 2 ≤ B := by
    rw [hBdef]
    norm_num
  have hBpos : 0 < B := by omega
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := (2 ^ 37 : ℝ) / (Real.log 2) ^ 2 with hLdef
  set c : ℕ → ℝ := fun j => 6 * ((1 / 2 : ℝ) ^ j) + L * (1 / ((((j + 1 : ℕ)) : ℝ) ^ 2))
    with hcdef
  have hgeo : Summable (fun j : ℕ => ((1 / 2 : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeo6 : Summable (fun j : ℕ => 6 * ((1 / 2 : ℝ) ^ j)) := hgeo.mul_left 6
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun j : ℕ => 1 / (((((j + 1 : ℕ)) : ℝ) ^ 2))) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ) ^ 2)) 1).mpr hp
  have hLsum : Summable (fun j : ℕ => L * (1 / (((((j + 1 : ℕ)) : ℝ) ^ 2)))) :=
    hshift.mul_left L
  have hadd :
      Summable
        (fun j : ℕ => 6 * ((1 / 2 : ℝ) ^ j) + L * (1 / (((((j + 1 : ℕ)) : ℝ) ^ 2)))) :=
    hgeo6.add hLsum
  have hc : Summable c := by
    rw [hcdef]
    exact hadd
  refine summable_of_sum_Ico_pow_le _ c B hB2 ?_ hc ?_
  · intro n
    by_cases h : n.Prime ∧ (n + 2).Prime
    · simp only [h]
      positivity
    · simp only [h, ↓reduceIte, le_refl]
  · intro j
    set Bj : ℕ := B ^ j with hBjdef
    set Bj1 : ℕ := B ^ (j + 1) with hBj1def
    set Y : ℕ := 2 ^ j with hYdef
    have hBjpos : 0 < Bj := Nat.pow_pos hBpos
    have hYpos : 0 < Y := Nat.pow_pos (by norm_num)
    have hY1 : 1 ≤ Y := by omega
    have hBjRpos : (0 : ℝ) < ((Bj : ℕ) : ℝ) := Nat.cast_pos.mpr hBjpos
    have hBjRne : ((Bj : ℕ) : ℝ) ≠ 0 := ne_of_gt hBjRpos
    set Cb : ℝ := 2 / ((Bj : ℕ) : ℝ) with hCbdef
    have hCbnonneg : 0 ≤ Cb := by
      rw [hCbdef]
      positivity
    have hblock_le : ∑ p ∈ Finset.Ico Bj Bj1,
          (if p.Prime ∧ (p + 2).Prime then
            (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)
          else 0)
        ≤ Cb * (brunTwinCount Bj1 : ℝ) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_card_nsmul _ _ Cb ?_).trans ?_
      · intro p hp
        have hplo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have hrecip {n : ℕ} (hn : Bj ≤ n) : (1 : ℝ) / n ≤ 1 / Bj :=
          one_div_le_one_div_of_le hBjRpos (Nat.cast_le.mpr hn)
        rw [hCbdef, show (2 : ℝ) = 1 + 1 by norm_num, add_div]
        exact add_le_add (hrecip hplo) (hrecip (hplo.trans (Nat.le_add_right p 2)))
      · rw [nsmul_eq_mul, mul_comm]
        have hsub : Finset.Ico Bj Bj1 ⊆ Finset.range Bj1 := fun _ hx =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
        apply mul_le_mul_of_nonneg_left _ hCbnonneg
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    have hleCb := hblock_le.trans (mul_le_mul_of_nonneg_left (brunTwinCount_le Y Bj1 hY1)
      hCbnonneg)
    have hscale {x y : ℝ} (h : x / 2 ^ (32 * j) ≤ y) : Cb * x ≤ 2 * y := by
      have hBjcast : (Bj : ℝ) = 2 ^ (32 * j) := brun_cast_Bj j
      rw [hCbdef, hBjcast, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have hterm1 : Cb * ((Y : ℝ) ^ 2 + 1) ≤ 4 * ((1 / 2 : ℝ) ^ j) := by
      rw [hYdef, brun_cast_Y_sq, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
      exact hscale (brun_pow2_add_one_div_le j)
    have hterm3 : Cb * ((Y : ℝ) ^ 24) ≤ 2 * ((1 / 2 : ℝ) ^ j) := by
      rw [hYdef, brun_cast_Y_pow24]
      exact hscale (brun_pow24_div_le j)
    have hBj1_eq : Bj1 = Bj * B := by
      rw [hBj1def, hBjdef]
      exact pow_succ B j
    have hBj1R : ((Bj1 : ℕ) : ℝ) = ((Bj : ℕ) : ℝ) * ((B : ℕ) : ℝ) := by
      rw [hBj1_eq, Nat.cast_mul]
    have hBR : ((B : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by
      rw [hBdef]
      push_cast
      ring
    have h8B : 8 * ((B : ℕ) : ℝ) = (2 : ℝ) ^ 35 := by
      rw [hBR]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, ← pow_add]
    have hYposR : (0 : ℝ) < ((Y : ℕ) : ℝ) := Nat.cast_pos.mpr hYpos
    have hlogYpos : 0 < Real.log (((Y : ℕ) : ℝ) + 1) :=
      Real.log_pos (by linarith)
    have hlogY2pos : (0 : ℝ) < (Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2 := by positivity
    have hlogY2ne : (Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2 ≠ 0 := ne_of_gt hlogY2pos
    have hj1pos : (0 : ℝ) < ((((j + 1 : ℕ)) : ℝ)) := by
      have h : (0 : ℕ) < j + 1 := Nat.succ_pos j
      exact_mod_cast h
    have hj1sqpos : (0 : ℝ) < ((((j + 1 : ℕ)) : ℝ) ^ 2) := pow_pos hj1pos 2
    have hj1sqne : ((((j + 1 : ℕ)) : ℝ) ^ 2) ≠ 0 := ne_of_gt hj1sqpos
    have hlog2sqpos : (0 : ℝ) < (Real.log 2) ^ 2 := pow_pos hlog2pos 2
    have hlog2sqne : (Real.log 2) ^ 2 ≠ 0 := ne_of_gt hlog2sqpos
    have hsq' : (((j + 1 : ℕ) : ℝ) ^ 2) * (Real.log 2) ^ 2 ≤
        4 * (Real.log ((Y : ℝ) + 1)) ^ 2 := by
      rw [← mul_pow, hYdef]
      exact sq_le_four_mul_sq (mul_nonneg (Nat.cast_nonneg _) hlog2pos.le) (brun_log_mul_le j)
    have h2_35pos : (0 : ℝ) < (2 : ℝ) ^ 35 := by positivity
    have h237 : (2 : ℝ) ^ 37 = 4 * (2 : ℝ) ^ 35 := by
      have h : (37 : ℕ) = 35 + 2 := by norm_num
      rw [h, pow_add]
      norm_num
    have hterm2 : Cb * (4 * ((Bj1 : ℕ) : ℝ) / (Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2)
        ≤ L * (1 / (((((j + 1 : ℕ)) : ℝ) ^ 2))) := by
      rw [hCbdef, hBj1R]
      have hLHS_eq : (2 / ((Bj : ℕ) : ℝ)) *
            (4 * (((Bj : ℕ) : ℝ) * ((B : ℕ) : ℝ)) / (Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2)
          = (8 * ((B : ℕ) : ℝ)) / (Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2 := by
        field_simp
        ring
      rw [hLHS_eq, h8B, hLdef]
      have hDpos : (0 : ℝ) < (Real.log 2) ^ 2 * ((((j + 1 : ℕ)) : ℝ) ^ 2) :=
        mul_pos hlog2sqpos hj1sqpos
      have hRHS_eq : ((2 : ℝ) ^ 37 / (Real.log 2) ^ 2) * (1 / (((((j + 1 : ℕ)) : ℝ) ^ 2)))
          = (2 : ℝ) ^ 37 / ((Real.log 2) ^ 2 * (((((j + 1 : ℕ)) : ℝ) ^ 2))) := by
        field_simp
      rw [hRHS_eq, div_le_div_iff₀ hlogY2pos hDpos]
      have hmul := mul_le_mul_of_nonneg_left hsq' (le_of_lt h2_35pos)
      have hLHS_rw : (2 : ℝ) ^ 35 * ((Real.log 2) ^ 2 * (((((j + 1 : ℕ)) : ℝ) ^ 2)))
          = (2 : ℝ) ^ 35 * ((((((j + 1 : ℕ)) : ℝ) ^ 2) * ((Real.log 2) ^ 2))) := by
        ring
      have hRHS_rw : (2 : ℝ) ^ 37 * ((Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2)
          = (2 : ℝ) ^ 35 * (4 * ((Real.log (((Y : ℕ) : ℝ) + 1)) ^ 2)) := by
        rw [h237]
        ring
      rw [hLHS_rw, hRHS_rw]
      exact hmul
    refine hleCb.trans ?_
    rw [mul_add, mul_add, add_right_comm, hcdef]
    refine add_le_add ?_ hterm2
    exact (add_le_add hterm1 hterm3).trans_eq (by ring)

end MathlibExt.NumberTheory.PrimeCounting.BrunTwinPrimeReciprocalsWanted
end
