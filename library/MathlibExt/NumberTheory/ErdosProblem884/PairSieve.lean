/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.SelbergSieve
public import MathlibExt.NumberTheory.SelbergSieve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.SmoothNumbers.ReciprocalSumLowerBound

/-!
# Sieving prime pairs with a variable shift

The polynomial `n * (n + h)` detects both forbidden residues at once. A period count bounds the
remainder; truncating the finite Euler product by its first moment gives a uniform level-sum bound.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps
open Finset

private abbrev Root (R : Type*) [Ring R] (h : ℕ) := {x : R // x * (x + h) = 0}

/-- Number of forbidden residue classes for the shift `h` and modulus `d`. -/
private noncomputable def rootCount (h d : ℕ) := Nat.card {x : ZMod d // x * (x + h) = 0}

private theorem rootCount_coprime (h m n : ℕ) (hmn : m.Coprime n) :
    rootCount h (m * n) = rootCount h m * rootCount h n := by
  let e := ZMod.chineseRemainder hmn
  let f : Root (ZMod (m * n)) h ≃ Root (ZMod m × ZMod n) h :=
    e.toEquiv.subtypeEquiv fun x ↦ by
      change _ ↔ e x * (e x + (h : ZMod m × ZMod n)) = 0
      rw [← map_natCast e, ← map_add, ← map_mul, map_eq_zero_iff e e.injective]
  let g : Root (ZMod m × ZMod n) h ≃ Root (ZMod m) h × Root (ZMod n) h :=
    (Equiv.subtypeEquivProp (by funext x; exact propext Prod.ext_iff)).trans
      Equiv.subtypeProdEquivProd
  exact (Nat.card_congr (f.trans g)).trans (Nat.card_prod _ _)

private theorem rootCount_prime {h p : ℕ} (hp : p.Prime) (hh : ¬p ∣ h) : rootCount h p = 2 := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  have hn : (h : ZMod p) ≠ 0 := fun he ↦ hh ((ZMod.natCast_eq_zero_iff _ _).mp he)
  change Set.ncard {x : ZMod p | x * (x + h) = 0} = 2
  have he : {x : ZMod p | x * (x + h) = 0} = {0, -(h : ZMod p)} := by
    ext x
    simp [add_eq_zero_iff_eq_neg]
  rw [he, Set.ncard_pair (by simpa using hn)]

/-- Proportion of forbidden classes at a modulus; the value at zero is zero. -/
private noncomputable def pairDensity (h : ℕ) : ArithmeticFunction ℝ where
  toFun d := (rootCount h d : ℝ) / d
  map_zero' := by simp

private theorem pairDensity_mult (h : ℕ) : (pairDensity h).IsMultiplicative := by
  constructor
  · have h1 : rootCount h 1 = 1 := by
      let rootNonempty : Nonempty (Root (ZMod 1) h) := ⟨⟨0, by simp⟩⟩
      exact Nat.card_unique
    change (rootCount h 1 : ℝ) / (1 : ℕ) = 1
    simp [h1]
  · intro m n hmn
    change ((rootCount h (m * n) : ℝ) / (m * n : ℕ)) = _ * _
    rw [rootCount_coprime h m n hmn]
    push_cast
    exact mul_div_mul_comm _ _ _ _


/-- Indicator of `d` dividing the polynomial value at `n`. -/
private def hit (h d n : ℕ) : ℝ := if d ∣ n * (n + h) then 1 else 0

private theorem hit_one_period (h d : ℕ) (hd : 0 < d) :
    ∑ n ∈ range d, hit h d n = (rootCount h d : ℝ) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [← Fin.sum_univ_eq_sum_range]
    change _ = (Nat.card {x : ZMod (d + 1) // x * (x + (h : ZMod (d + 1))) = 0} : ℝ)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.sum_boole]
    apply sum_congr rfl
    intro i _
    unfold hit
    congr 1
    have H := ZMod.natCast_eq_zero_iff (i.val * (i.val + h)) (d + 1)
    push_cast at H
    have hi : ((i.val : ℕ) : ZMod (d + 1)) = (show Fin (d + 1) from i) :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact propext (by simpa only [hi] using H.symm)

private theorem hit_bounds (h d n : ℕ) : 0 ≤ hit h d n ∧ hit h d n ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem hit_shift (h d q n : ℕ) : hit h d (q * d + n) = hit h d n := by
  have he : q * d + n ≡ n [MOD d] := by simp [Nat.ModEq]
  unfold hit
  have hv := (he.mul (he.add_right h)).dvd_iff (dvd_refl d)
  simp only [hv]

private theorem hit_full (h d q : ℕ) (hd : 0 < d) :
    ∑ n ∈ range (q * d), hit h d n = (q : ℝ) * rootCount h d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [hit_shift, hit_one_period h d hd, Nat.cast_succ, add_mul, one_mul]

private theorem period_error (h d N : ℕ) (hd : 0 < d) :
    |(∑ n ∈ range N, hit h d n) - (pairDensity h d) * N| ≤ (d : ℝ) := by
  let q := N / d
  let r := N % d
  have decomp : q * d + r = N := by simp [q, r, mul_comm, Nat.div_add_mod]
  have splitSum : (∑ n ∈ range N, hit h d n) =
      q * (rootCount h d : ℝ) + ∑ n ∈ range r, hit h d n := by
    conv_lhs => rw [← decomp, sum_range_add, hit_full h d q hd]
    simp only [hit_shift]
  have bound (v : ℕ) : (∑ n ∈ range v, hit h d n) ≤ (v : ℝ) := by
    simpa using sum_le_sum (s := range v) (fun n _ ↦ (hit_bounds h d n).2)
  have hR : (rootCount h d : ℝ) ≤ d := (hit_one_period h d hd) ▸ bound d
  have hR0 : (0 : ℝ) ≤ rootCount h d := Nat.cast_nonneg _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hrem : (r : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hcount := (bound r).trans hrem
  have hcount0 := sum_nonneg (s := range r) (fun n _ ↦ (hit_bounds h d n).1)
  have hmean : (pairDensity h d) * N = q * (rootCount h d : ℝ) + (rootCount h d : ℝ) / d * r := by
    change (rootCount h d : ℝ) / d * N = _
    rw [← decomp, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hfrac : (rootCount h d : ℝ) / d ≤ 1 := (div_le_one hd').mpr hR
  have htop := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg r)
  have hbot := mul_nonneg (div_nonneg hR0 hd'.le) (Nat.cast_nonneg r)
  rw [splitSum, hmean, abs_le]
  constructor <;> linarith

open Finset MathlibExt.SelbergSieve

/-- Sifting primes for shift `h`. -/
private def pairPrimes (h z : ℕ) := (Nat.primesLE z).filter (fun p ↦ ¬ p ∣ 2 * h)

private theorem prime_in_block {h z p : ℕ} (hp : p ∈ pairPrimes h z) :
    p.Prime ∧ 2 < p ∧ ¬ p ∣ h := by
  obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
  have hpr := (Nat.mem_primesLE.mp hp₁).2
  have hn : p ≠ 2 := by rintro rfl; exact hp₂ (dvd_mul_right ..)
  exact ⟨hpr, lt_of_le_of_ne hpr.two_le hn.symm, fun hph ↦ hp₂ (hph.trans (dvd_mul_left ..))⟩

private theorem squarefree_block (h z : ℕ) : Squarefree (∏ p ∈ pairPrimes h z, p) := by
  have hh := Nat.primeFactors_prod (s := pairPrimes h z) (fun _ hp ↦ (prime_in_block hp).1)
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ pairPrimes h z, p)
  rwa [hh] at hs

private theorem block_factor_mem {h z p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ pairPrimes h z, q) :
    p ∈ pairPrimes h z := by
  have hh := Nat.primeFactors_prod (s := pairPrimes h z) (fun _ hq ↦ (prime_in_block hq).1)
  rw [← hh]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (squarefree_block h z).ne_zero⟩

/-- Selberg sieve on the injective support `n(n+h)`, `0 ≤ n < X`. -/
private noncomputable def pairSieve (h z X : ℕ) : BoundingSieve where
  support := (range X).image (fun n ↦ n * (n + h))
  prodPrimes := ∏ p ∈ pairPrimes h z, p
  prodPrimes_squarefree := by exact squarefree_block h z
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := X
  nu := pairDensity h
  nu_mult := by exact pairDensity_mult h
  nu_pos_of_prime := by
    intro p hp hd
    change 0 < (rootCount h p : ℝ) / p
    rw [rootCount_prime hp (prime_in_block (block_factor_mem hp hd)).2.2]
    exact div_pos (by norm_num) (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hh := (prime_in_block (block_factor_mem hp hd)).2
    change (rootCount h p : ℝ) / p < 1
    rw [rootCount_prime hp hh.2, div_lt_one (Nat.cast_pos.mpr hp.pos)]
    exact_mod_cast hh.1

private theorem value_injective (h : ℕ) : Function.Injective (fun n : ℕ ↦ n * (n + h)) := by
  apply StrictMono.injective
  intro a b hab
  exact (Nat.mul_le_mul_right (a + h) hab.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hab h) (Nat.zero_lt_of_lt hab))

private theorem sieve_rem (h z X d : ℕ) (hd : 0 < d) : |(pairSieve h z X).rem d| ≤ (d : ℝ) := by
  unfold BoundingSieve.rem BoundingSieve.multSum
  change |(∑ x ∈ (range X).image (fun n ↦ n * (n + h)), if d ∣ x then (1 : ℝ) else 0) - _| ≤ _
  rw [sum_image (value_injective h).injOn]
  exact period_error h d X hd

private theorem nu_ge (h z X d : ℕ) (hd : d ∣ (pairSieve h z X).prodPrimes) :
    1 ≤ (d : ℝ) * (pairSieve h z X).nu d := by
  have hd0 := ne_zero_of_dvd_ne_zero (pairSieve h z X).prodPrimes_ne_zero hd
  let nonzeroD : NeZero d := ⟨hd0⟩
  have hr : 0 < rootCount h d := Nat.card_pos_iff.mpr ⟨⟨⟨0, by simp⟩⟩, inferInstance⟩
  change 1 ≤ (d : ℝ) * ((rootCount h d : ℝ) / d)
  rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)]
  exact_mod_cast hr

private theorem sifted_upper (h z X R : ℕ) (hR : 1 ≤ R) :
    (pairSieve h z X).siftedSum ≤ X / levelSum (pairSieve h z X) R + (R : ℝ) ^ 12 := by
  let s := pairSieve h z X
  have hu := BoundingSieve.upperMoebius_lambdaSquared _ (levelWeights_one s R hR)
  have he := levelWeights_errSum_le s R hR (nu_ge h z X) (fun d hd ↦
    sieve_rem h z X d (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)))
  have hm := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hu
  rw [levelWeights_mainSum s R hR, mul_one_div] at hm
  exact hm.trans (add_le_add_right he _)

/-- The smaller members `n` of prime pairs `(n, n + h)` with `z < n < X`. -/
@[expose] public def primePairStarts (h z X : ℕ) : Finset ℕ :=
  (range X).filter fun n ↦ z < n ∧ n.Prime ∧ (n + h).Prime

/-- Number of prime pairs with first prime in `(z, X)`. -/
@[expose] public def primePairCount (h z X : ℕ) := (primePairStarts h z X).card

/-- Finite upper bound, uniform in the shift, before estimating the Selberg level sum. -/
private theorem primePairCount_le (h z X R : ℕ) (hR : 1 ≤ R) :
    (primePairCount h z X : ℝ) ≤ X / levelSum (pairSieve h z X) R + (R : ℝ) ^ 12 := by
  refine le_trans ?_ (sifted_upper h z X R hR)
  unfold BoundingSieve.siftedSum
  change _ ≤ ∑ x ∈ (range X).image (fun n ↦ n * (n + h)),
    if (∏ q ∈ pairPrimes h z, q).Coprime x then (1 : ℝ) else 0
  rw [sum_image (value_injective h).injOn, sum_boole]
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn'
  obtain ⟨hnX, hzn, hn, hnh⟩ := mem_filter.mp hn'
  apply mem_filter.mpr ⟨hnX, ?_⟩
  by_contra hbad
  obtain ⟨p, hp, hpd, hpp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hpz := (Nat.mem_primesLE.mp (mem_filter.mp (block_factor_mem hp hpd)).1).1
  rcases hp.dvd_mul.mp hpp with hpn | hpn
  · have heq := (Nat.dvd_prime hn).mp hpn
    have hp2 := hp.two_le
    rcases heq with heq | heq <;> omega
  · have heq := (Nat.dvd_prime hnh).mp hpn
    have hp2 := hp.two_le
    rcases heq with heq | heq <;> omega


private theorem subset_cost {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) :
    (∑ t ∈ s.powerset, (∏ p ∈ t, w p) * ∑ p ∈ t, c p) =
      (∏ p ∈ s, (1 + w p)) * ∑ p ∈ s, w p * c p / (1 + w p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he := ih (fun p h ↦ hw p (mem_insert_of_mem h))
    have hn : 1 + w a ≠ 0 := by linarith [hw a (mem_insert_self a s)]
    rw [sum_powerset_insert ha, prod_insert ha, sum_insert ha]
    have hentry (t) (ht : t ∈ s.powerset) :
        (∏ p ∈ insert a t, w p) * (∑ p ∈ insert a t, c p) =
          (w a * c a) * (∏ p ∈ t, w p) + w a * ((∏ p ∈ t, w p) * ∑ p ∈ t, c p) := by
      have hat : a ∉ t := fun h ↦ ha (mem_powerset.mp ht h)
      rw [prod_insert hat, sum_insert hat]
      ring
    rw [sum_congr rfl hentry, sum_add_distrib, ← mul_sum, ← mul_sum, he, ← prod_one_add]
    field_simp
    ring

/-- At least half of a finite Euler product lies on subsets of cost at most `B`,
provided the mean cost is at most `B/2`. -/
private theorem truncated_mass {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hc : ∀ p ∈ s, 0 ≤ c p) {B : ℝ} (hB : 0 < B)
    (hmean : (∑ p ∈ s, w p * c p / (1 + w p)) ≤ B / 2) :
    (∏ p ∈ s, (1 + w p)) / 2 ≤
      ∑ t ∈ s.powerset, if (∑ p ∈ t, c p) ≤ B then ∏ p ∈ t, w p else 0 := by
  classical
  let m := fun t : Finset ι ↦ ∏ p ∈ t, w p
  let C := fun t : Finset ι ↦ ∑ p ∈ t, c p
  have h (t : Finset ι) (ht : t ∈ s.powerset) :
      B * m t ≤ B * (if C t ≤ B then m t else 0) + m t * C t := by
    have hm : 0 ≤ m t := prod_nonneg (fun p h ↦ hw p (mem_powerset.mp ht h))
    have hC : 0 ≤ C t := sum_nonneg (fun p h ↦ hc p (mem_powerset.mp ht h))
    split_ifs with hcut
    · linarith [mul_nonneg hm hC]
    · simpa only [mul_zero, zero_mul, zero_add, mul_comm B] using
        mul_le_mul_of_nonneg_left (le_of_not_ge hcut) hm
  have hh := sum_le_sum h
  simp only [sum_add_distrib, ← mul_sum, m, C, subset_cost s w c hw, ← prod_one_add] at hh
  have hp : 0 ≤ ∏ p ∈ s, (1 + w p) := prod_nonneg fun p h ↦ by linarith [hw p h]
  apply le_of_mul_le_mul_left (a := B) _ hB
  linarith [mul_le_mul_of_nonneg_left hmean hp]


private theorem log_le_euler (y : ℕ) :
    Real.log y ≤ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy
  have hpos : 0 < ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) :=
    prod_pos fun p hp ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀
      (Nat.one_lt_cast.mpr (Nat.prime_of_mem_primesLE hp).one_lt))
  rw [prod_inv_distrib, ← one_div, le_div_iff₀ hpos]
  simpa [sum_filter, hy1] using
    Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (Nat.cast_nonneg y) ∅

open Finset MathlibExt.SelbergSieve

/-- Squarefree subset weight of one sifting prime. -/
private noncomputable def localW (p : ℕ) : ℝ := 2 / (p - 2 : ℝ)

private theorem term_prime {h z X p : ℕ} (hp : p ∈ pairPrimes h z) :
    (pairSieve h z X).selbergTerms p = localW p := by
  have ⟨hpr, hp2, hph⟩ := prime_in_block hp
  have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
  rw [BoundingSieve.selbergTerms_apply, hpr.primeFactors, prod_singleton]
  change ((rootCount h p : ℝ) / p) * (1 - (rootCount h p : ℝ) / p)⁻¹ = _
  rw [rootCount_prime hpr hph]
  simp only [Nat.cast_ofNat, localW]
  field_simp

private theorem pairPrimes_mono (h : ℕ) {y z : ℕ} (hyz : y ≤ z) : pairPrimes h y ⊆ pairPrimes h z :=
  filter_subset_filter _ (Nat.primesLE_mono hyz)

private theorem truncated_subset_le (h z X R y : ℕ) (hyz : y ≤ z) (hR : 0 < R) :
    (∑ t ∈ (pairPrimes h y).powerset, if (∑ p ∈ t, Real.log p) ≤ Real.log R then
      ∏ p ∈ t, localW p else 0) ≤ levelSum (pairSieve h z X) R := by
  classical
  let s := pairSieve h z X
  let v := fun t : Finset ℕ ↦ ∏ p ∈ t, p
  let T := (pairPrimes h y).powerset.filter (fun t : Finset ℕ ↦ (∑ p ∈ t, Real.log p) ≤ Real.log R)
  have hts {t : Finset ℕ} (ht : t ∈ T) := mem_powerset.mp (mem_filter.mp ht).1
  have hpr {t : Finset ℕ} (ht : t ∈ T) (p) (hp : p ∈ t) := (prime_in_block (hts ht hp)).1
  rw [← sum_filter]
  apply sum_le_sum_of_injOn (s := T) (t := levelSet s R) v
  · intro a ha b hb hab
    exact (Nat.primeFactors_prod (hpr ha)).symm.trans
      ((congrArg Nat.primeFactors hab).trans (Nat.primeFactors_prod (hpr hb)))
  · intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have htz := (hts ht).trans (pairPrimes_mono h hyz)
    have hdvd : v t ∣ s.prodPrimes :=
      Finset.prod_dvd_prod_of_subset t (pairPrimes h z) (fun p ↦ p) htz
    have hpos : 0 < v t := prod_pos fun p hp ↦ (hpr ht p hp).pos
    have hlog : Real.log (v t) = ∑ p ∈ t, Real.log p := by
      dsimp only [v]; rw [Nat.cast_prod, Real.log_prod]
      exact fun p hp ↦ Nat.cast_ne_zero.mpr (hpr ht p hp).ne_zero
    have H := (mem_filter.mp ht).2
    rw [← hlog] at H
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, s.prodPrimes_ne_zero⟩,
      by exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hR)).mp H⟩
  · intro t ht
    rw [show s.selbergTerms (v t) = ∏ p ∈ t, s.selbergTerms p from
      s.selbergTerms_isMultiplicative.map_prod_of_prime t (hpr ht)]
    exact (prod_congr rfl (fun p hp ↦ (term_prime ((pairPrimes_mono h hyz) (hts ht hp))).symm)).le
  · exact fun d hd _ ↦ (s.selbergTerms_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).le

/-- Small sifting primes, up to the thirty-second root of the level, give at least
half of their untruncated product. -/
private theorem half_le_level (h z X R y : ℕ) (hy : 2 ≤ y) (hyz : y ≤ z) (hyR : y ^ 32 ≤ R) :
    (∏ p ∈ pairPrimes h y, (1 + localW p)) / 2 ≤ levelSum (pairSieve h z X) R := by
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hy0 := zero_lt_one.trans hy1
  have hlog : 32 * Real.log y ≤ Real.log R := by
    have hpow : (y : ℝ) ^ 32 ≤ R := by exact_mod_cast hyR
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (pow_pos hy0 32) hpow
  have hR : 0 < Real.log R := lt_of_lt_of_le (by linarith [Real.log_pos hy1]) hlog
  apply le_trans _ (truncated_subset_le h z X R y hyz
    (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hR))
  refine truncated_mass _ localW (fun p : ℕ ↦ Real.log p) ?_
    (fun p _ ↦ Real.log_natCast_nonneg p) hR ?_
  · intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (prime_in_block hp).2.1
    exact div_nonneg (by norm_num) (by linarith)
  · have hi (p : ℕ) (hp : p ∈ pairPrimes h y) :
        localW p * Real.log p / (1 + localW p) = 2 * (Real.log p / p) := by
      have hp' : (2 : ℝ) < p := by exact_mod_cast (prime_in_block hp).2.1
      dsimp [localW]
      field_simp
      ring
    rw [sum_congr rfl hi, ← mul_sum]
    have hsub : pairPrimes h y ⊆ Nat.primesLE y := filter_subset _ _
    have hs := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    linarith [hs, Nat.sum_primesLE_log_div_le y]

open Finset MathlibExt.SelbergSieve

/-- Square of the Euler factor at exponent one. -/
@[expose] public noncomputable def localBad (p : ℕ) : ℝ := ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2

/-- Cost of omitting the prime divisors of `a`. -/
@[expose] public noncomputable def badCost (a : ℕ) := ∏ p ∈ a.primeFactors, localBad p

private theorem localBad_ge {p : ℕ} (hp : p.Prime) : 1 ≤ localBad p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h := inv_lt_one_of_one_lt₀ hp'
  have he : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by
    linarith [show 0 ≤ (p : ℝ)⁻¹ by positivity])
  exact one_le_pow₀ he

private theorem localBad_le_localW {h z p : ℕ} (hp : p ∈ pairPrimes h z) :
    localBad p ≤ 1 + localW p := by
  have ⟨hp', hh⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primesLE hp'
  have hpne : p ≠ 2 := by rintro rfl; exact hh (dvd_mul_right ..)
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (lt_of_le_of_ne hpr.two_le hpne.symm)
  unfold localBad localW
  have h1 : (1 : ℝ) < p := by linarith
  have h2 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
  field_simp
  nlinarith

private theorem log_sq_le_cost (y h : ℕ) (hh : 0 < h) :
    (Real.log y) ^ 2 ≤ badCost (2 * h) * ∏ p ∈ pairPrimes h y, (1 + localW p) := by
  have hb : Nat.primesLE y \ pairPrimes h y ⊆ (2 * h).primeFactors := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    have hd : p ∣ 2 * h := by_contra fun hn ↦ hp₂ (mem_filter.mpr ⟨hp₁, hn⟩)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp₁, hd, by positivity⟩
  have hbad := prod_le_prod_of_subset_of_one_le₀ (f := localBad) hb
    (fun p _ ↦ sq_nonneg _) (fun p hp _ ↦ localBad_ge (Nat.prime_of_mem_primeFactors hp))
  have hgood := prod_le_prod₀ (s := pairPrimes h y) (fun p _ ↦ sq_nonneg _)
    (fun p hp ↦ localBad_le_localW hp)
  have he := pow_le_pow_left₀ (Real.log_natCast_nonneg y) (log_le_euler y) 2
  rw [← prod_pow] at he
  change _ ≤ ∏ p ∈ Nat.primesLE y, localBad p at he
  rw [← prod_sdiff (show pairPrimes h y ⊆ Nat.primesLE y from filter_subset _ _)] at he
  exact he.trans (mul_le_mul hbad hgood (prod_nonneg fun _ _ ↦ sq_nonneg _)
    (prod_nonneg fun _ _ ↦ sq_nonneg _))

/-- For a positive shift `h`, a cutoff `2 ≤ y ≤ z` and level `R ≥ y^32`, the prime-pair count
is at most `2 X badCost(2h) / log(y)² + R^12`. -/
public theorem uniform_pair_bound (h z X R y : ℕ) (hh : 0 < h) (hy : 2 ≤ y) (hyz : y ≤ z)
    (hyR : y ^ 32 ≤ R) : (primePairCount h z X : ℝ) ≤
    2 * X * badCost (2 * h) / (Real.log y) ^ 2 + (R : ℝ) ^ 12 := by
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hr : 1 ≤ R := (Nat.one_le_pow _ _ (by omega)).trans hyR
  have hc : 0 ≤ badCost (2 * h) := prod_nonneg fun _ _ ↦ sq_nonneg _
  have hg := (levelSum_ge_one (pairSieve h z X) R hr)
  have he := log_sq_le_cost y h hh
  have hm := mul_le_mul_of_nonneg_left (half_le_level h z X R y hy hyz hyR) hc
  apply (primePairCount_le h z X R hr).trans (add_le_add_left _ _)
  apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < levelSum (pairSieve h z X) R)
    (sq_pos_of_pos (Real.log_pos hy1))).mpr
  have hk : (Real.log y) ^ 2 ≤ 2 * badCost (2 * h) * levelSum (pairSieve h z X) R := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg X)]

end MathlibExt.NumberTheory.ReciprocalDivisorGaps
