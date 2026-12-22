/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.Combinatorics.Additive.ZeroSumSubsequenceCount
import MathlibExt.Combinatorics.BinomialPowerBounds
import MathlibExt.NumberTheory.PrimeCounting.Chebyshev
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.AACarmichaelAuxiliaryPrimes
public import MathlibExt.NumberTheory.AACarmichaelAuxiliaryProduct
public import MathlibExt.NumberTheory.AACarmichaelGcd

/-!
# Counting generalized Carmichael numbers with prescribed shifted gcd

`MetaMathlibExt.aaCarmichael_count_ge_of_least_prime_in_progression_bound` gives an eventual
lower bound for the count of $(a,a)$-Carmichael numbers with prescribed shifted gcd, assuming
a bound on the least prime in each reduced residue class. For nonzero $a$, two sets of primes
supply factors whose shifts have gcd $\nu$. Products congruent to one modulo a common multiple
of the shifts give the counting bound. The case $a=0$ follows from the count for $a=1$, $\nu=8$.
-/

namespace MetaMathlibExt

open Finset Filter Real
open scoped BigOperators

private theorem prod_primes_inj {S T : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (h : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  simpa only [Nat.primeFactors_prod hS, Nat.primeFactors_prod hT]
    using congrArg Nat.primeFactors h

private theorem assemble_aa {a : ℤ} {ν P M : ℕ} {U : Finset ℕ}
    (hP : P.Prime) (hPU : P ∉ U) (hPM : (P : ℤ) - a = M)
    (hU : ∀ p ∈ U, Nat.Prime p ∧ ((p : ℤ) - a) ∣ (M : ℤ))
    (hν : ∀ p ∈ insert P U, (ν : ℤ) ∣ (p : ℤ) - a)
    (hprod : ∏ p ∈ U, (p : ZMod M) = 1)
    {p q : ℕ} (hp : p ∈ U) (hq : q ∈ U) (hg : Int.gcd ((p : ℤ) - a) (q - a) = ν) :
    IsAACarmichael a (P * ∏ p ∈ U, p) ∧
      (P * ∏ p ∈ U, p).primeFactors.gcd (fun r => (r : ℤ) - a) = (ν : ℤ) := by
  classical
  let n := P * ∏ p ∈ U, p
  have hpr : ∀ r ∈ insert P U, Nat.Prime r := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hP
    · exact (hU _ hr).1
  have hf : n.primeFactors = insert P U := by
    rw [← Nat.primeFactors_prod hpr, prod_insert hPU]
  have hPcast : (P : ZMod M) = (a : ZMod M) := by
    have hz := congrArg (fun x : ℤ => (x : ZMod M)) hPM
    push_cast at hz
    simpa [sub_eq_zero] using hz
  have hmod : (M : ℤ) ∣ (n : ℤ) - a := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    dsimp only [n]
    push_cast
    rw [hprod, mul_one, hPcast]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hs := Nat.squarefree_prod_primeFactors n
    rwa [hf, prod_insert hPU] at hs
  · rw [hf]
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · rwa [hPM]
    · exact (hU _ hr).2.trans hmod
  · rw [hf]
    apply dvd_antisymm_of_normalize_eq Finset.normalize_gcd
      (Int.normalize_of_nonneg (Nat.cast_nonneg ν))
    · rw [← hg]
      exact Int.dvd_coe_gcd (gcd_dvd (mem_insert_of_mem hp)) (gcd_dvd (mem_insert_of_mem hq))
    · exact dvd_gcd_iff.mpr hν

private theorem gcd_eq_one_of_no_common_prime (b : ℤ) (N : ℕ)
    (h : ∀ r : ℕ, Nat.Prime r → r ∣ N → ¬ (r : ℤ) ∣ b) :
    Int.gcd b N = 1 := by
  by_contra hne
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
  exact h r hr (Int.natCast_dvd_natCast.mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_right b N)))
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left b N))

private theorem choose_shift_residue (a : ℤ) (D B : ℕ)
    (hD : Int.gcd a D = 1) (hB : B ≠ 0) (hodd : Odd (a + D)) :
    ∃ c : ℕ, Nat.Coprime c B ∧
      Int.gcd (a + (D : ℤ) * c) (D * ∏ r ∈ B.primeFactors, r : ℕ) = 1 := by
  classical
  let S := B.primeFactors
  let R := ∏ r ∈ S, r
  let f (r : ℕ) : ℕ := if (r : ℤ) ∣ a + D then 2 else 1
  have hpr (r : ℕ) (hr : r ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hpair : (S : Set ℕ).Pairwise fun p q => Nat.Coprime p q :=
    fun p hp q hq hpq => (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq
  let c := Nat.chineseRemainderOfFinset f id S (fun r hr => (hpr r hr).ne_zero) hpair
  have hres (r : ℕ) (hr : r ∈ S) : ((c : ℕ) : ℤ) ≡ (f r : ℤ) [ZMOD (r : ℤ)] :=
    Int.natCast_modEq_iff.mpr (c.prop r hr)
  have htwo (r : ℕ) (hd : (r : ℤ) ∣ a + D) : r ≠ 2 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := hodd
    omega
  have hnot (r : ℕ) (hr : r ∈ S) : ¬ (r : ℤ) ∣ (f r : ℤ) := by
    by_cases hd : (r : ℤ) ∣ a + D
    · have hne := htwo r hd
      have hle := (hpr r hr).two_le
      simp only [f, ite_eq_left hd]
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd.mp hh : r ∣ 2)
      omega
    · simp only [f, ite_eq_right hd, Nat.cast_one]
      intro h
      have h' : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
      exact (hpr r hr).not_dvd_one h'
  have hrel (r : ℕ) (hr : r ∈ S) : ¬ (r : ℤ) ∣ a + (D : ℤ) * f r := by
    by_cases hd : (r : ℤ) ∣ a + D
    · simp only [f, ite_eq_left hd]
      intro hh
      have hrd : (r : ℤ) ∣ (D : ℤ) := by
        convert dvd_sub hh hd using 1; ring
      have hra := dvd_sub hd hrd
      have h1 : (r : ℤ) ∣ (1 : ℤ) := by
        have hrA : (r : ℤ) ∣ a := by simpa using hra
        have hg := Int.dvd_coe_gcd hrA hrd
        rwa [hD, Nat.cast_one] at hg
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (hpr r hr).one_lt)
        (Int.natCast_dvd.mp h1)
    · simp [f, hd]
  refine ⟨(c : ℕ), ?_, ?_⟩
  · change Nat.gcd (c : ℕ) B = 1
    rw [← Int.gcd_natCast_natCast]
    apply gcd_eq_one_of_no_common_prime
    intro r hr hrB
    have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr, hrB, hB⟩
    intro hc
    exact hnot r hrS ((hres r hrS).dvd_iff.mp hc)
  · change Int.gcd (a + (D : ℤ) * (c : ℕ)) (D * R : ℕ) = 1
    apply gcd_eq_one_of_no_common_prime
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hrD | hrR
    · intro hb
      have hrd : (r : ℤ) ∣ (D : ℤ) := Int.natCast_dvd.mpr hrD
      have hra := dvd_sub hb (dvd_mul_of_dvd_left hrd ((c : ℕ) : ℤ))
      have h1 : (r : ℤ) ∣ (1 : ℤ) := by
        have hrA : (r : ℤ) ∣ a := by simpa using hra
        have hg := Int.dvd_coe_gcd hrA hrd
        rwa [hD, Nat.cast_one] at hg
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hr.one_lt) (Int.natCast_dvd.mp h1)
    · have hrS : r ∈ S := by
        rw [← Nat.primeFactors_prod hpr]
        exact Nat.mem_primeFactors.mpr
          ⟨hr, hrR, (prod_pos fun r hr => (hpr r hr).pos).ne'⟩
      intro hb
      have hm := (Int.ModEq.refl a).add ((Int.ModEq.refl (D : ℤ)).mul (hres r hrS))
      exact hrel r hrS (hm.dvd_iff.mp hb)

private theorem exists_short_product_one {M E : ℕ} [NeZero M] (hE : 0 < E)
    (hpow : ∀ u : (ZMod M)ˣ, u ^ E = 1) {ι : Type*} (S : Finset ι)
    (g : ι → (ZMod M)ˣ) (hcount : (M.totient : ℝ) * (1 - 1 / E) ^ S.card < 1) :
    ∃ U ⊆ S, U.Nonempty ∧ ∏ i ∈ U, g i = 1 := by
  classical
  let C := DirichletCharacter ℂ M
  let c : ℝ := 1 - 1 / E
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [sub_nonneg, div_le_one hE']
    exact_mod_cast hE
  -- For each index, keep the characters outside a largest fiber of evaluation.
  have reduce (T : Finset ι) (F : Finset C) :
      ∃ w : ι → ℂ, ((F.filter fun χ => ∀ i ∈ T, χ (g i) ≠ w i).card : ℝ) ≤
        F.card * c ^ T.card := by
    induction T using Finset.induction_on generalizing F with
    | empty => exact ⟨0, by simp⟩
    | @insert i T hi ih =>
      let roots := Polynomial.nthRootsFinset E (1 : ℂ)
      have hmaps (χ : C) (_ : χ ∈ F) : χ (g i) ∈ roots := by
        have hp : (g i : ZMod M) ^ E = 1 := by
          simpa using congrArg Units.val (hpow (g i))
        exact (Polynomial.mem_nthRootsFinset hE (1 : ℂ)).mpr (by rw [← map_pow, hp, map_one])
      have hroots : roots.card ≤ E :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots E 1)
      have hnonempty : roots.Nonempty :=
        ⟨1, (Polynomial.mem_nthRootsFinset hE (1 : ℂ)).mpr (one_pow _)⟩
      obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hnonempty
        (b := (F.card : ℝ) / E) (by
          rw [nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hroots) (by positivity)).trans ?_
          rw [mul_div_cancel₀ _ hE'.ne'])
      let F' := F.filter fun χ => χ (g i) ≠ r
      have hF' : (F'.card : ℝ) ≤ F.card * c := by
        have hadd := card_filter_add_card_filter_not (s := F) (p := fun χ => χ (g i) = r)
        change (F.filter fun χ => χ (g i) = r).card + F'.card = F.card at hadd
        have hadd' : ((F.filter fun χ => χ (g i) = r).card : ℝ) + F'.card = F.card := by
          exact_mod_cast hadd
        calc
          (F'.card : ℝ) ≤ F.card - F.card / E := by linarith
          _ = F.card * c := by dsimp [c]; ring
      obtain ⟨w, hw⟩ := ih F'
      refine ⟨Function.update w i r, ?_⟩
      have hfilter : (F.filter fun χ => ∀ j ∈ insert i T,
          χ (g j) ≠ Function.update w i r j) =
          F'.filter fun χ => ∀ j ∈ T, χ (g j) ≠ w j := by
        ext χ
        simp only [F', mem_filter, forall_mem_insert, Function.update_self]
        have heq : ∀ j ∈ T, Function.update w i r j = w j :=
          fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
        rw [and_assoc]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun j hj => by rw [heq j hj]
      rw [hfilter, card_insert_of_notMem hi, pow_succ]
      exact hw.trans (by nlinarith [mul_le_mul_of_nonneg_right hF' (pow_nonneg hc T.card)])
  have hcard : Fintype.card C = M.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
  obtain ⟨w, hw⟩ := reduce S univ
  have hempty : (univ.filter fun χ : C => ∀ i ∈ S, χ (g i) ≠ w i) = ∅ := by
    apply card_eq_zero.mp
    rw [card_univ, hcard] at hw
    exact Nat.lt_one_iff.mp (by exact_mod_cast hw.trans_lt hcount)
  have hkill (χ : C) : ∃ i ∈ S, χ (g i) = w i := by
    by_contra! h
    have : χ ∈ (univ.filter fun ψ : C => ∀ i ∈ S, ψ (g i) ≠ w i) :=
      mem_filter.mpr ⟨mem_univ _, h⟩
    simp only [hempty, notMem_empty] at this
  by_contra! hfree
  let A (χ : C) (i : ι) := - (w i)⁻¹ * χ (g i)
  have hzero (χ : C) : ∏ i ∈ S, (A χ i + 1) = 0 := by
    obtain ⟨i, hi, hiw⟩ := hkill χ
    apply prod_eq_zero hi
    have hne : w i ≠ 0 := by
      rw [← hiw]
      exact ((g i).isUnit.map χ).ne_zero
    simp [A, hiw, hne]
  have hexpand (χ : C) : ∏ i ∈ S, (A χ i + 1) =
      ∑ U ∈ S.powerset, (∏ i ∈ U, -(w i)⁻¹) * χ (∏ i ∈ U, (g i : ZMod M)) := by
    rw [prod_add]
    simp only [prod_const_one, mul_one, A, prod_mul_distrib, map_prod]
  have hsum := sum_congr (rfl : (univ : Finset C) = univ) (fun χ _ => hexpand χ)
  simp only [hzero, sum_const_zero] at hsum
  have hsum' : (0 : ℂ) = ∑ U ∈ S.powerset, (∏ i ∈ U, -(w i)⁻¹) *
      (if (∏ i ∈ U, (g i : ZMod M)) = 1 then (M.totient : ℂ) else 0) := calc
    _ = _ := hsum
    _ = ∑ U ∈ S.powerset, ∑ χ : C,
        (∏ i ∈ U, -(w i)⁻¹) * χ (∏ i ∈ U, (g i : ZMod M)) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun U _ => ?_
      rw [← mul_sum, DirichletCharacter.sum_characters_eq]
  have hone (U : Finset ι) (hU : U ∈ S.powerset) (hUne : U ≠ ∅) :
      (∏ i ∈ U, (g i : ZMod M)) ≠ 1 := by
    intro hh
    apply hfree U (mem_powerset.mp hU) (nonempty_iff_ne_empty.mpr hUne)
    exact Units.ext (by simpa using hh)
  rw [sum_eq_single ∅] at hsum'
  · simp at hsum'
    exact (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.ne M).bot_lt).ne') hsum'.symm
  · intro U hU hUne
    simp [hone U hU hUne]
  · exact fun h => False.elim (h (empty_mem_powerset S))

private def LeastPrimeBound (A : ℝ) (l₀ : ℕ) : Prop :=
  ∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, Int.gcd b l = 1 →
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD l] ∧ (p : ℝ) < l * log l ^ A

private theorem prime_with_coprime_multiplier {A : ℝ} (hA : 0 ≤ A) {l₀ : ℕ}
    (hbound : LeastPrimeBound A l₀) (a : ℤ) (D B : ℕ)
    (hD : Int.gcd a D = 1) (hodd : Odd (a + D)) (ha : a.natAbs < D)
    (hl : l₀ ≤ D) (hB : 1 < B) :
    ∃ k p : ℕ, 0 < k ∧ Nat.Coprime k B ∧ p.Prime ∧ (p : ℤ) = D * k + a ∧
      (k : ℝ) ≤ 1 + (B : ℝ) * log (D * B) ^ A := by
  obtain ⟨c, hc, hcD⟩ := choose_shift_residue a D B hD (by omega) hodd
  let R := ∏ r ∈ B.primeFactors, r
  have hR : 0 < R := prod_pos fun r hr => (Nat.prime_of_mem_primeFactors hr).pos
  have hRB : R ≤ B := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd B)
  obtain ⟨p, hp, hpmod, hpsize⟩ := hbound (D * R)
    (hl.trans (Nat.le_mul_of_pos_right D hR)) (a + (D : ℤ) * c) hcD
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hpmod.symm
  let k : ℤ := (c : ℤ) + (R : ℤ) * j
  have hpk : (p : ℤ) = (D : ℤ) * k + a := by
    push_cast at hj
    dsimp [k]
    linear_combination hj
  have hkmod : k ≡ (c : ℤ) [ZMOD (R : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-j, ?_⟩
    dsimp [k]
    ring
  have hkneq : k ≠ 0 := by
    obtain ⟨r, hr, hrB⟩ := Nat.exists_prime_and_dvd hB.ne'
    have hrR : r ∣ R := dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hrB, by omega⟩)
    have hnr : ¬ r ∣ c := fun hrc => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hrc hrB)
    intro hk
    have hm := hkmod.of_dvd (Int.natCast_dvd.mpr hrR)
    exact hnr (Int.natCast_dvd.mp (hm.dvd_iff.mp (hk ▸ dvd_zero (r : ℤ))))
  have hkpos : 0 < k := by
    by_contra! h
    have hk : k ≤ -1 := by omega
    have hd : (0 : ℤ) ≤ D := by omega
    have had : a < (D : ℤ) := by omega
    have hpd := mul_le_mul_of_nonneg_left hk hd
    have hpn : (0 : ℤ) ≤ p := by omega
    linarith
  let K := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hKpos : 0 < K := by omega
  have hpk' : (p : ℤ) = (D : ℤ) * K + a := by rwa [hK]
  refine ⟨K, p, hKpos, ?_, hp, hpk', ?_⟩
  · change Nat.gcd K B = 1
    rw [← Int.gcd_natCast_natCast, hK]
    apply gcd_eq_one_of_no_common_prime
    intro r hr hrB hrk
    have hrR : r ∣ R := dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hrB, by omega⟩)
    have hm := hkmod.of_dvd (Int.natCast_dvd.mpr hrR)
    exact hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp (hm.dvd_iff.mp hrk)) hrB)
  · have hDpos : 0 < D := by omega
    have hDR : 1 ≤ (D : ℝ) * R := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hDpos hR))
    have hpB : (p : ℝ) < (D : ℝ) * B * log (D * B) ^ A := by
      push_cast at hpsize
      refine hpsize.trans_le ?_
      have hmul : (D : ℝ) * R ≤ (D : ℝ) * B := by gcongr
      exact mul_le_mul hmul
        (rpow_le_rpow (log_nonneg hDR) (log_le_log (by positivity) hmul) hA)
        (rpow_nonneg (log_nonneg hDR) _) (by positivity)
    have haR : -(a : ℝ) ≤ D := by exact_mod_cast (by omega : -a ≤ (D : ℤ))
    have heq : (p : ℝ) = (D : ℝ) * K + a := by exact_mod_cast hpk'
    have hD' : (0 : ℝ) < D := by exact_mod_cast hDpos
    apply le_of_mul_le_mul_left _ hD'
    nlinarith only [hpB, heq, haR]

private theorem select_common_multiplier {D : Finset ℕ} {K : ℕ} {a : ℤ} {ν : ℕ}
    (hν : 0 < ν) (hK : 0 < K) (Good : ℕ → Prop)
    (hD : ∀ d ∈ D, ∃ k p : ℕ, k ∈ Icc 1 K ∧ Good k ∧ p.Prime ∧
      (p : ℤ) = d * k * ν + a) :
    ∃ k ∈ Icc 1 K, ∃ P : Finset ℕ, (D.card : ℝ) / K ≤ P.card ∧
      (P.Nonempty → Good k) ∧
      ∀ p ∈ P, p.Prime ∧ ∃ d ∈ D, (p : ℤ) = d * k * ν + a := by
  classical
  have hw (d : D) := hD d d.property
  choose k p hk hg hp hshift using hw
  have hmap : ∀ d ∈ D.attach, k d ∈ Icc 1 K := fun d _ => hk d
  have hI : (Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  obtain ⟨j, hj, hjcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hI
    (b := (D.card : ℝ) / K) (by
      have hK' : (K : ℝ) ≠ 0 := by positivity
      simp [Nat.card_Icc, hK', mul_div_cancel₀])
  let T := D.attach.filter fun d => k d = j
  refine ⟨j, hj, T.image p, ?_, ?_, ?_⟩
  · have hjpos : (0 : ℤ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hν' : (0 : ℤ) < ν := by exact_mod_cast hν
    rw [card_image_of_injOn]
    · exact hjcard
    · intro x hx y hy heq
      have hxj : k x = j := (mem_filter.mp hx).2
      have hyj : k y = j := (mem_filter.mp hy).2
      have hxshift := hshift x
      have hyshift := hshift y
      rw [heq, hxj] at hxshift
      rw [hyj] at hyshift
      have hxy : (x.val : ℤ) * (j * ν : ℤ) = y.val * (j * ν : ℤ) := by
        linear_combination hyshift - hxshift
      have heq' := mul_right_cancel₀ (mul_pos hjpos hν').ne' hxy
      exact Subtype.ext (by exact_mod_cast heq')
  · rintro ⟨q, hq⟩
    obtain ⟨d, hd, _⟩ := mem_image.mp hq
    exact (mem_filter.mp hd).2 ▸ hg d
  · intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact ⟨hp d, d, d.property, (mem_filter.mp hd).2 ▸ hshift d⟩

private theorem divisor_pool (S : Finset ℕ) (r : ℕ) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (_hhi : 0 ≤ hi)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ lo ≤ (q : ℝ) ∧ (q : ℝ) ≤ hi) :
    ∃ D : Finset ℕ, D.card = S.card.choose r ∧
      ∀ d ∈ D, d ∣ ∏ q ∈ S, q ∧ d.primeFactors.card = r ∧
        lo ^ r ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi ^ r := by
  classical
  let D := (S.powersetCard r).image fun T => ∏ q ∈ T, q
  refine ⟨D, ?_, ?_⟩
  · rw [card_image_of_injOn, card_powersetCard]
    intro T hT U hU heq
    have hTS := (mem_powersetCard.mp hT).1
    have hUS := (mem_powersetCard.mp hU).1
    apply prod_primes_inj (fun q hq => (hS q (hTS hq)).1)
      (fun q hq => (hS q (hUS hq)).1) heq
  · intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    obtain ⟨hTS, hTr⟩ := mem_powersetCard.mp hT
    have hpr : ∀ q ∈ T, Nat.Prime q := fun q hq => (hS _ (hTS hq)).1
    refine ⟨prod_dvd_prod_of_subset T S id hTS, ?_, ?_, ?_⟩
    · rw [Nat.primeFactors_prod hpr, hTr]
    · rw [Nat.cast_prod, ← hTr, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => hlo) (fun q hq => (hS q (hTS hq)).2.1)
    · rw [Nat.cast_prod, ← hTr, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun q hq => (hS q (hTS hq)).2.2)

private def counted (a : ℤ) (ν : ℕ) (X : ℝ) : Set ℕ :=
  {n : ℕ | (n : ℝ) ≤ X ∧ IsAACarmichael a n ∧
    n.primeFactors.gcd (fun p => (p : ℤ) - a) = ν}

private theorem counted_finite (a : ℤ) (ν : ℕ) (X : ℝ) : (counted a ν X).Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt X
  apply (Set.finite_Iio k).subset
  intro n hn
  exact_mod_cast hn.1.trans_lt hk

private theorem count_from_pools {a : ℤ} {ν P M t D : ℕ} {X : ℝ}
    {S T : Finset ℕ} (hP : P.Prime) (hPM : (P : ℤ) - a = M) (hνM : ν ∣ M)
    (hPS : P ∉ S) (hPT : P ∉ T) (hST : Disjoint S T)
    (hshift : ∀ p ∈ S ∪ T, p.Prime ∧ ((p : ℤ) - a) ∣ (M : ℤ) ∧
      (ν : ℤ) ∣ (p : ℤ) - a)
    (hgcd : ∀ p ∈ S, ∀ q ∈ T, Int.gcd ((p : ℤ) - a) ((q : ℤ) - a) = ν)
    (hzero : ∀ g : Fin D → (ZMod M)ˣ, ∃ U : Finset (Fin D), U.Nonempty ∧
      ∏ i ∈ U, g i = 1)
    (hunit : ∀ p ∈ S ∪ T, IsUnit (p : ZMod M))
    (hT : T.Nonempty) (hTprod : ∏ p ∈ T, (p : ZMod M) = 1)
    (hDt : D < t) (htS : t < S.card) (B : ℝ) (hB : 1 ≤ B) (hb : ∀ p ∈ S ∪ T, (p : ℝ) ≤ B)
    (hX : (P : ℝ) * B ^ (t + T.card) ≤ X) :
    (S.card : ℝ) ^ (t - D) ≤ (t : ℝ) ^ t * ((counted a ν X).ncard : ℝ) := by
  classical
  let goodLen (n : ℕ) := ∀ g : Fin n → (ZMod M)ˣ, ∃ V : Finset (Fin n), V.Nonempty ∧
    ∏ i ∈ V, g i = 1
  have hex : ∃ n, goodLen n := ⟨D, hzero⟩
  let d := Nat.find hex
  have hd : IsLeast {n | goodLen n} d :=
    ⟨Nat.find_spec hex, fun _ hn => Nat.find_min' hex hn⟩
  have hdD : d ≤ D := hd.2 hzero
  let e : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
  let g (i : Fin S.card) : (ZMod M)ˣ :=
    (hunit (e i) (mem_union_left _ (e i).property)).unit
  let Good := univ.filter fun V : Finset (Fin S.card) =>
    t - d ≤ V.card ∧ V.card ≤ t ∧ ∏ i ∈ V, g i = 1
  have hchoose : S.card.choose t ≤ S.card.choose d * Good.card :=
    choose_le_choose_mul_card_prod_eq_one d hd _ _ htS (hdD.trans_lt hDt) g
  let lift (V : Finset (Fin S.card)) : Finset ℕ :=
    V.map (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hsub (V : Finset (Fin S.card)) : lift V ⊆ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_map.mp hp
    exact (e i).property
  let num (V : Finset (Fin S.card)) : ℕ := ∏ p ∈ insert P (lift V ∪ T), p
  have hpr (V : Finset (Fin S.card)) (p : ℕ) (hp : p ∈ insert P (lift V ∪ T)) :
      p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact hP
    · exact (hshift p (union_subset_union (hsub V) Subset.rfl hp)).1
  have hinj : Set.InjOn num ↑Good := by
    intro V hV W hW hVW
    have hbad := prod_primes_inj (hpr V) (hpr W) hVW
    apply map_injective (f := e.toEmbedding.trans (Function.Embedding.subtype _))
    change lift V = lift W
    ext p
    by_cases hp : p ∈ S
    · have hnP : p ≠ P := fun he => hPS (he ▸ hp)
      have hnT : p ∉ T := fun ht => disjoint_left.mp hST hp ht
      have he := Iff.of_eq (congrArg (fun U : Finset ℕ => p ∈ U) hbad)
      simpa [mem_insert, mem_union, hnP, hnT] using he
    · exact iff_of_false (fun hv => hp (hsub V hv)) (fun hw => hp (hsub W hw))
  have hmaps : Set.MapsTo num ↑Good (counted a ν X) := by
    intro V hV
    obtain ⟨_, hVlow, hVhigh, hVprod⟩ := mem_filter.mp (mem_coe.mp hV)
    have hVne : V.Nonempty := card_pos.mp (by omega)
    let U := lift V ∪ T
    have hPU : P ∉ U := fun h => (mem_union.mp h).elim (fun h' => hPS (hsub V h')) hPT
    have hUV : Disjoint (lift V) T := hST.mono_left (hsub V)
    have hUsub : U ⊆ S ∪ T := union_subset_union (hsub V) Subset.rfl
    have hUprod : ∏ p ∈ U, (p : ZMod M) = 1 := by
      rw [prod_union hUV, hTprod, mul_one, prod_map]
      have h := congrArg (Units.coeHom (ZMod M)) hVprod
      rw [map_prod, map_one] at h
      simpa [g] using h
    obtain ⟨i, hi⟩ := hVne
    obtain ⟨q, hq⟩ := hT
    have hp : (e i : ℕ) ∈ U := mem_union_left _ (mem_map.mpr ⟨i, hi, rfl⟩)
    have hν' (r : ℕ) (hr : r ∈ insert P U) : (ν : ℤ) ∣ (r : ℤ) - a := by
      rcases mem_insert.mp hr with rfl | hr
      · rw [hPM]
        exact Int.natCast_dvd.mpr hνM
      · exact (hshift r (hUsub hr)).2.2
    have hgood := assemble_aa hP hPU hPM
      (fun p hp => ⟨(hshift p (hUsub hp)).1, (hshift p (hUsub hp)).2.1⟩)
      hν' hUprod hp (mem_union_right _ hq) (hgcd _ (e i).property q hq)
    have hcard : U.card ≤ t + T.card := by
      rw [card_union_of_disjoint hUV, card_map]
      exact Nat.add_le_add_right hVhigh _
    change (num V : ℝ) ≤ X ∧ IsAACarmichael a (num V) ∧ _
    dsimp only [num]
    rw [prod_insert hPU]
    refine ⟨?_, hgood⟩
    push_cast
    apply le_trans _ hX
    gcongr
    calc
      (∏ p ∈ U, (p : ℝ)) ≤ ∏ _ ∈ U, B := by
        exact prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => hb p (hUsub hp))
      _ = B ^ U.card := prod_const _
      _ ≤ B ^ (t + T.card) := pow_le_pow_right₀ hB hcard
  have hcard : Good.card ≤ (counted a ν X).ncard := by
    have heq : (Good.image num).card = Good.card := card_image_of_injOn hinj
    rw [← heq, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (counted_finite a ν X)
    intro n hn
    obtain ⟨V, hV, rfl⟩ := mem_image.mp (mem_coe.mp hn)
    exact hmaps hV
  have hr : 1 ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hfirst : ((S.card : ℝ) / t) ^ t ≤ S.card.choose t :=
    Nat.div_pow_le_choose htS.le
  have hlast : (S.card.choose d : ℝ) ≤ (S.card : ℝ) ^ D :=
    (by exact_mod_cast Nat.choose_le_pow S.card d : (S.card.choose d : ℝ) ≤
      (S.card : ℝ) ^ d).trans (pow_le_pow_right₀ hr hdD)
  have hbound : ((S.card : ℝ) / t) ^ t ≤ (S.card : ℝ) ^ D * (counted a ν X).ncard :=
    hfirst.trans ((by exact_mod_cast hchoose : (S.card.choose t : ℝ) ≤
      (S.card.choose d : ℝ) * Good.card).trans (by gcongr))
  rw [div_pow, div_le_iff₀ (pow_pos ht _)] at hbound
  apply le_of_mul_le_mul_left _ (pow_pos (lt_of_lt_of_le zero_lt_one hr) D)
  rw [← pow_add, Nat.add_sub_of_le hDt.le]
  exact hbound.trans_eq (by ring)

private noncomputable def primeBand (z : ℕ) : Finset ℕ :=
  (Iic z).filter (fun r : ℕ => r.Prime ∧ (z : ℝ) / 2 ≤ r)

private theorem log_nat_atTop : Tendsto (fun z : ℕ => log (z : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem primeBand_card_lower :
    ∀ᶠ z : ℕ in atTop, (z : ℝ) / (4 * log z) ≤ (primeBand z).card := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have hp := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have htheta := Chebyshev.theta_isEquivalent_of_primeCounting_isEquivalent
    ((hp.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))).trans (hf.div (hf.log tendsto_id)))
  have h := htheta.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 10)
  have hhalf : Tendsto (fun z : ℕ => ((z / 2 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
    filter_upwards [eventually_ge_atTop (2 * n)] with z hz
    omega
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hhalf.eventually h,
    eventually_gt_atTop (1 : ℕ)] with z hz hz₂ hz₁
  change ‖Chebyshev.theta z - z‖ ≤ 1 / 10 * ‖(z : ℝ)‖ at hz
  change ‖Chebyshev.theta (z / 2 : ℕ) - (z / 2 : ℕ)‖ ≤
    1 / 10 * ‖((z / 2 : ℕ) : ℝ)‖ at hz₂
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _), abs_le] at hz hz₂
  have hm : 2 * ((z / 2 : ℕ) : ℝ) ≤ z := by exact_mod_cast (by omega : 2 * (z / 2) ≤ z)
  let T := z.primesLE \ (z / 2).primesLE
  have hT : T ⊆ primeBand z := by
    intro p hp
    rcases mem_sdiff.mp hp with ⟨hp, hnp⟩
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hgt : z / 2 < p := lt_of_not_ge (fun h => hnp (Nat.mem_primesLE.mpr ⟨h, hpr⟩))
    have h₂ : (z : ℝ) ≤ 2 * p := by exact_mod_cast (by omega : z ≤ 2 * p)
    exact mem_filter.mpr ⟨mem_Iic.mpr hle, hpr, by linarith⟩
  have hl : (z : ℝ) / 4 ≤ ∑ p ∈ T, log p := by
    dsimp only [T]
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self z 2)),
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
    linarith [hz.1, hz₂.2]
  have hz' : 1 < (z : ℝ) := by exact_mod_cast hz₁
  have hu : (∑ p ∈ T, log p) ≤ (primeBand z).card * log z := calc
    _ ≤ ∑ p ∈ primeBand z, log p := sum_le_sum_of_subset_of_nonneg hT fun p hp _ =>
      log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_lt.le)
    _ ≤ ∑ _ ∈ primeBand z, log z := sum_le_sum fun p hp =>
      log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
        (by exact_mod_cast mem_Iic.mp (mem_filter.mp hp).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  apply (div_le_iff₀ (mul_pos (by norm_num) (log_pos hz'))).mpr
  linarith

private theorem auxiliary_pool {A : ℝ} (hA : 2 ≤ A) {l₀ : ℕ} (hbound : LeastPrimeBound A l₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ log z ^ (2 * A) ∧
      ∃ Q : Finset ℕ, exp (log z ^ 2 - (2 + δ) * log z * log (log z)) ≤ (Q.card : ℝ) ∧
      ∀ q ∈ Q, q.Prime ∧ (∃ g : ℕ, g ∣ ∏ r ∈ primeBand z, r ∧
        g.primeFactors.card = ⌊log z⌋₊ ∧ q = g * j + 1) ∧
        log z ^ 2 - log 6 * log z ≤ log q ∧
        log q ≤ log z ^ 2 + δ * log z * log (log z) := by
  have hwtop := log_nat_atTop
  have hwltop := tendsto_log_atTop.comp hwtop
  have hratio := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [primeBand_card_lower, hwtop.eventually_ge_atTop (max 2 (4 * A + 2)),
    hwltop.eventually_ge_atTop (max 1 ((log 4 + 1 + 2 * A) / δ + (2 * A + log 2) / δ)),
    hwtop.eventually hratio, eventually_ge_atTop (2 * max l₀ 2),
    rpow_log_le_prime_of_eq_mul_add_one_of_dvd_prod_primes A] with z hz hw hwlog hratio hzbig hsize
  let w := log (z : ℝ)
  let r := ⌊w⌋₊
  let K := ⌊w ^ (2 * A)⌋₊
  have hw2 : 2 ≤ w := le_trans (le_max_left ..) hw
  have hwpos : 0 < w := by linarith
  have hwlog1 : 1 ≤ log w := le_trans (le_max_left ..) hwlog
  have hwlogpos : 0 ≤ log w := by linarith
  have hδmain : log 4 + 1 + 2 * A ≤ δ * log w := by
    have ha : 0 ≤ (2 * A + log 2) / δ :=
      div_nonneg (by linarith [log_nonneg (by norm_num : 1 ≤ (2 : ℝ))]) hδ.le
    have hh := (le_max_right ..).trans hwlog
    change _ ≤ log w at hh
    have hh' : (log 4 + 1 + 2 * A) / δ ≤ log w := by linarith
    exact (div_le_iff₀ hδ).mp hh' |>.trans_eq (mul_comm ..)
  have hδupper : 2 * A + log 2 ≤ δ * w := by
    have ha : 0 ≤ (log 4 + 1 + 2 * A) / δ :=
      div_nonneg (by linarith [log_nonneg (by norm_num : 1 ≤ (4 : ℝ))]) hδ.le
    have hh := (le_max_right ..).trans hwlog
    change _ ≤ log w at hh
    have hh' : (2 * A + log 2) / δ ≤ log w := by linarith
    have h := (div_le_iff₀ hδ).mp hh'
    have hwle : log w ≤ w := (log_le_sub_one_of_pos hwpos).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hwle hδ.le]
  have hr : 1 ≤ r := Nat.le_floor (by simpa using (show 1 ≤ w by linarith))
  have hrw : (r : ℝ) ≤ w := Nat.floor_le hwpos.le
  have hwr : w - 1 ≤ (r : ℝ) := by linarith [Nat.lt_floor_add_one w]
  have hK : 0 < K := Nat.floor_pos.mpr
    (one_le_rpow (by linarith : 1 ≤ w) (by linarith : 0 ≤ 2 * A))
  have hKle : (K : ℝ) ≤ w ^ (2 * A) := Nat.floor_le (by positivity)
  have hzr : (2 : ℝ) ≤ z := by exact_mod_cast (by omega : 2 ≤ z)
  obtain ⟨G, hGcard, hG⟩ := divisor_pool (primeBand z) r ((z : ℝ) / 2) z
    (by positivity) (by positivity) (fun q hq => ⟨(mem_filter.mp hq).2.1,
      (mem_filter.mp hq).2.2, by exact_mod_cast mem_Iic.mp (mem_filter.mp hq).1⟩)
  have hgen : ∀ g ∈ G, ∃ j q : ℕ, j ∈ Icc 1 K ∧ True ∧ q.Prime ∧
      (q : ℤ) = g * j * (1 : ℕ) + 1 := by
    intro g hg
    obtain ⟨_, _, hglo, hghi⟩ := hG g hg
    have hgmin : (z : ℝ) / 2 ≤ g := by
      have h : ((z : ℝ) / 2) ^ (1 : ℕ) ≤ ((z : ℝ) / 2) ^ r :=
        pow_le_pow_right₀ (by linarith : 1 ≤ (z : ℝ) / 2) hr
      simpa using h.trans hglo
    have hgbig : max l₀ 2 ≤ g := by
      have hzbig' : 2 * ((max l₀ 2 : ℕ) : ℝ) ≤ z := by exact_mod_cast hzbig
      exact_mod_cast (show ((max l₀ 2 : ℕ) : ℝ) ≤ g by linarith)
    have hgpos : 0 < g := by omega
    obtain ⟨q, hq, hqmod, hqle⟩ := hbound g ((le_max_left ..).trans hgbig) 1 (by simp)
    have hmod : g ∣ q - 1 := by
      apply (Nat.modEq_iff_dvd' (hq.one_lt.le : 1 ≤ q)).mp
      exact (Int.natCast_modEq_iff.mp (by exact hqmod)).symm
    obtain ⟨j, hj⟩ := hmod
    have hqeq : q = g * j + 1 := by have := hq.two_le; omega
    have hjpos : 0 < j := by
      by_contra! hh
      simp only [show j = 0 by omega, mul_zero, zero_add] at hqeq
      exact hq.ne_one hqeq
    have hglog : log (g : ℝ) ≤ w ^ 2 := calc
      _ ≤ log ((z : ℝ) ^ r) := log_le_log (by positivity) hghi
      _ = (r : ℝ) * w := log_pow ..
      _ ≤ w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrw hwpos.le]
    have hjreal : (j : ℝ) ≤ w ^ (2 * A) := calc
      _ ≤ log (g : ℝ) ^ A := by
        have hqeq' : (q : ℝ) = (g : ℝ) * j + 1 := by exact_mod_cast hqeq
        apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < g)
        nlinarith only [hqeq', hqle]
      _ ≤ (w ^ (2 : ℝ)) ^ A := rpow_le_rpow
        (log_nonneg (by exact_mod_cast hgpos)) (by simpa only [rpow_two] using hglog) (by linarith)
      _ = w ^ (2 * A) := (rpow_mul hwpos.le ..).symm
    refine ⟨j, q, mem_Icc.mpr ⟨hjpos, Nat.le_floor hjreal⟩, trivial, hq, ?_⟩
    exact_mod_cast (by simpa using hqeq)
  obtain ⟨j, hj, Q, hQcard, _, hQ⟩ := select_common_multiplier (ν := 1) (by decide)
    hK (fun _ => True) hgen
  have hjlo := (mem_Icc.mp hj).1
  have hjhi := (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hKle
  refine ⟨j, hjlo, hjhi, Q, ?_, ?_⟩
  · have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hbase : (z : ℝ) / (4 * w ^ 2) ≤ (primeBand z).card / r := calc
      _ ≤ ((z : ℝ) / (4 * w)) / r := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hrw (show 0 ≤ 4 * w by positivity)]
      _ ≤ _ := div_le_div_of_nonneg_right hz hrpos.le
    have hZ : 0 < (z : ℝ) / (4 * w ^ 2) := by positivity
    have hlogZ : log ((z : ℝ) / (4 * w ^ 2)) = w - 2 * log w - log 4 := by
      rw [log_div (by positivity : (z : ℝ) ≠ 0) (by positivity),
        log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), log_pow]
      dsimp [w]
      ring
    have hlogK : log (K : ℝ) ≤ (2 * A) * log w :=
      (log_le_log hKpos hKle).trans_eq (log_rpow hwpos _)
    have hh : 0 ≤ w - 2 * log w - log 4 := by
      change ‖log w ^ (1 : ℝ)‖ ≤ 1 / 4 * ‖w ^ (1 : ℝ)‖ at hratio
      simp only [rpow_one, Real.norm_eq_abs, abs_of_nonneg hwpos.le,
        abs_of_nonneg hwlogpos] at hratio
      have hfour : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [log_two_lt_d9]
      have hwlarge := (le_max_right ..).trans hw
      change 4 * A + 2 ≤ w at hwlarge
      linarith
    have hbpos := hZ.trans_le hbase
    have hlogbase := log_le_log hZ hbase
    rw [hlogZ] at hlogbase
    have hrc : r ≤ (primeBand z).card := by
      have h := (log_nonneg_iff hbpos).mp (hh.trans hlogbase)
      rw [le_div_iff₀ hrpos, one_mul] at h
      exact_mod_cast h
    have hloglower : w ^ 2 - (2 + δ) * w * log w ≤
        (r : ℝ) * log ((primeBand z).card / (r : ℝ)) - log (K : ℝ) := by
      have hwlogle := (log_le_sub_one_of_pos hwpos).trans (by linarith : w - 1 ≤ w)
      have hδmul := mul_le_mul_of_nonneg_left hδmain hwpos.le
      have hmul := mul_le_mul_of_nonneg_right hwr hh
      have hmul' := mul_le_mul_of_nonneg_left hlogbase hrpos.le
      nlinarith only [hδmul, hmul, hmul', hlogK,
        mul_le_mul_of_nonneg_left hwlogle (show 0 ≤ 2 * A by linarith),
        hwlogpos, log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    calc
      _ ≤ ((primeBand z).card / (r : ℝ)) ^ r / K := by
        rw [← exp_log (div_pos (pow_pos hbpos _) hKpos), exp_le_exp,
          log_div (pow_ne_zero _ hbpos.ne') hKpos.ne', log_pow]
        exact hloglower
      _ ≤ (G.card : ℝ) / K := by
        apply div_le_div_of_nonneg_right _ hKpos.le
        rw [hGcard]
        exact Nat.div_pow_le_choose hrc
      _ ≤ (Q.card : ℝ) := hQcard
  · intro q hq
    obtain ⟨hqprime, g, hg, heq⟩ := hQ q hq
    have heq' : (q : ℤ) = (g : ℤ) * j + 1 := by simpa using heq
    have hqeq : q = g * j + 1 := by exact_mod_cast heq'
    obtain ⟨hgdvd, hgcard, _, _⟩ := hG g hg
    obtain ⟨hql, hqu⟩ := hsize j g q hjlo hjhi hgdvd hgcard hqprime hqeq
    refine ⟨hqprime, ⟨g, hgdvd, hgcard, hqeq⟩, ?_, ?_⟩
    · have hzpos : (0 : ℝ) < z := by positivity
      have hlog := log_le_log (rpow_pos_of_pos (by positivity : 0 < (z : ℝ) / 6) _) hql
      rw [log_rpow (by positivity), log_div hzpos.ne' (by norm_num)] at hlog
      change w * (w - log 6) ≤ log q at hlog
      nlinarith
    · have hlog := log_le_log (by exact_mod_cast hqprime.pos) hqu
      rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
        log_rpow (by positivity), log_rpow hwpos] at hlog
      change log (q : ℝ) ≤ log 2 + w * w + (2 * A) * log w at hlog
      nlinarith only [hlog, mul_le_mul_of_nonneg_right hδupper hwlogpos,
        mul_le_mul_of_nonneg_left hwlog1 (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private theorem prime_mem_of_dvd_prod {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  exact (Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hpq ▸ hq

private theorem coprime_of_prime_divisors {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b) : Nat.Coprime a b := by
  change a.gcd b = 1
  by_contra hn
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
  exact h p hp (hpd.trans (Nat.gcd_dvd_left ..)) (hpd.trans (Nat.gcd_dvd_right ..))

private theorem coprime_prime_products {U V : Finset ℕ} (hUV : Disjoint U V)
    (hU : ∀ q ∈ U, q.Prime) (hV : ∀ q ∈ V, q.Prime) :
    Nat.Coprime (∏ q ∈ U, q) (∏ q ∈ V, q) :=
  coprime_of_prime_divisors fun _ hp hpU hpV =>
    disjoint_left.mp hUV (prime_mem_of_dvd_prod hU hp hpU) (prime_mem_of_dvd_prod hV hp hpV)

private theorem odd_prod_prime_of_lt {U : Finset ℕ} (hU : ∀ q ∈ U, q.Prime ∧ 2 < q) :
    Odd (∏ q ∈ U, q) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  exact (lt_irrefl 2) ((hU 2 (prime_mem_of_dvd_prod (fun q hq => (hU q hq).1)
    Nat.prime_two h)).2)

set_option maxHeartbeats 650000 in
-- The size estimates for the divisor pool and its shifted primes use repeated real arithmetic.
private theorem shift_pool {A δ C : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ) (hC : 0 ≤ C)
    {l₀ : ℕ} (hbound : LeastPrimeBound A l₀) {a : ℤ} (ha : a ≠ 0) {ν : ℕ}
    (hν : 0 < ν) (hcop : Int.gcd a ν = 1) (hpar : Odd (a + ν)) :
    ∀ᶠ z : ℕ in atTop, ∀ Q : Finset ℕ, exp (log z ^ 2 - (2 + 2 * δ) * log z * log (log z)) ≤
      (Q.card : ℝ) → (∀ q ∈ Q, q.Prime ∧ log z ^ 2 - log 6 * log z ≤ log q ∧
        log q ≤ log z ^ 2 + δ * log z * log (log z)) →
      ∀ B : ℕ, 1 < B → (B : ℝ) ≤ (z : ℝ) ^ C →
      ∃ k : ℕ, 0 < k ∧ k.Coprime B ∧ (k : ℝ) ≤ (z : ℝ) ^ (C + 3 * A + 2) ∧
        ∃ P : Finset ℕ, exp ((z : ℝ) * (log z ^ 2 - (2 + 3 * δ) * log z * log (log z))) ≤
          (P.card : ℝ) ∧
          ∀ p ∈ P, p.Prime ∧ (∃ d : ℕ, d ∣ ∏ q ∈ Q, q ∧ d.primeFactors.card = z ∧
            (p : ℤ) = d * k * ν + a) ∧
            (z : ℝ) * log z ^ 2 / 3 ≤ log p ∧
            log p ≤ (z : ℝ) * (log z ^ 2 + 2 * δ * log z * log (log z)) := by
  let Kexp := C + 3 * A + 2
  have hKexp : 0 ≤ Kexp := by dsimp [Kexp]; linarith
  have hwtop := log_nat_atTop
  have hwltop := tendsto_log_atTop.comp hwtop
  have hztop : Tendsto (fun z : ℕ => (z : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hsmall' := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).bound
    (by positivity : 0 < 1 / (4 + 4 * δ))
  let H : ℝ := max (max l₀ (2 * a.natAbs)) 2
  filter_upwards [hwtop.eventually_ge_atTop
      (max (2 * log 6) (max 3 (max (log H + 2) (C + log (2 * ν) + 2)))),
    hwltop.eventually_ge_atTop (max 1 ((Kexp + 1) / δ)),
    hztop.eventually_ge_atTop ((Kexp + log (2 * ν)) / δ),
    hztop.eventually hsmall, hwtop.eventually hsmall',
    eventually_ge_atTop 2] with z hw hwlog hzlarge hsmall hsmall' hz
  intro Q hQcard hQ B hB hBbound
  let w := log (z : ℝ)
  have hw3 : 3 ≤ w := (le_max_left 3 _).trans ((le_max_right _ _).trans hw)
  have hwpos : 0 < w := by linarith
  have hwl : 1 ≤ log w := (le_max_left ..).trans hwlog
  have hlogν : 0 ≤ log (ν : ℝ) := log_nonneg (by exact_mod_cast hν)
  have hlog2ν : log (ν : ℝ) ≤ log (2 * ν) := log_le_log (by positivity) (by linarith)
  have hlog2ν₀ : 0 ≤ log (2 * ν : ℝ) := hlogν.trans hlog2ν
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hsmallZ : w ≤ (z : ℝ) / 2 := by
    change ‖w ^ (1 : ℝ)‖ ≤ _ at hsmall
    simp only [rpow_one, Real.norm_eq_abs, abs_of_nonneg hwpos.le, Nat.abs_cast] at hsmall
    linarith only [hsmall]
  have hslow : (2 + 2 * δ) * log w ≤ w / 2 := by
    have h : log w ≤ (1 / (4 + 4 * δ)) * w := by
      change ‖log w ^ (1 : ℝ)‖ ≤ _ * ‖w ^ (1 : ℝ)‖ at hsmall'
      simpa only [rpow_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ log w),
        abs_of_nonneg hwpos.le] using hsmall'
    have h' : log w * (4 + 4 * δ) ≤ w := (le_div_iff₀ (by positivity)).mp
      (by simpa [div_eq_mul_inv, mul_comm] using h)
    linarith only [h']
  have hsmallW : δ * log w ≤ w := by
    nlinarith only [hslow, hwpos.le, show 0 ≤ log w by linarith,
      mul_nonneg hδ.le (show 0 ≤ log w by linarith)]
  have hQlo : ∀ q ∈ Q, w ^ 2 / 2 ≤ log (q : ℝ) := by
    intro q hq
    have h := (le_max_left ..).trans hw
    nlinarith only [(hQ q hq).2.1, mul_le_mul_of_nonneg_right h hwpos.le]
  have haν : (0 : ℝ) < ν := by exact_mod_cast hν
  have haQ (q : ℕ) (hq : q ∈ Q) : (max a.natAbs 2 : ℕ) < q := by
    have hq' := hQlo q hq
    have hwH := (le_max_left (log H + 2) _).trans ((le_max_right 3 _).trans
      ((le_max_right (2 * log 6) _).trans hw))
    have hlogH : log H < log (q : ℝ) := by nlinarith [sq_nonneg (w - 1)]
    have hH : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right ..)
    have hHq := (log_lt_log_iff hH (Nat.cast_pos.mpr (hQ q hq).1.pos)).mp hlogH
    have hsmallH : ((max a.natAbs 2 : ℕ) : ℝ) ≤ H := by
      push_cast
      dsimp [H]
      apply max_le
      · have ha' : (a.natAbs : ℝ) ≤ 2 * a.natAbs := by
          linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]
        linarith [le_max_left (max (l₀ : ℝ) (2 * a.natAbs)) 2,
          le_max_right (l₀ : ℝ) (2 * a.natAbs)]
      · exact le_max_right ..
    exact_mod_cast hsmallH.trans_lt hHq
  obtain ⟨D, hDcard, hD⟩ := divisor_pool Q z (exp (w ^ 2 / 2))
    (exp (w ^ 2 + δ * w * log w)) (by positivity) (by positivity) (fun q hq => by
      refine ⟨(hQ q hq).1, ?_, ?_⟩
      · rw [← exp_log (Nat.cast_pos.mpr (hQ q hq).1.pos : (0 : ℝ) < q), exp_le_exp]
        exact hQlo q hq
      · rw [← exp_log (Nat.cast_pos.mpr (hQ q hq).1.pos : (0 : ℝ) < q), exp_le_exp]
        exact (hQ q hq).2.2)
  let K := ⌊(z : ℝ) ^ Kexp⌋₊
  have hK : 0 < K := Nat.floor_pos.mpr (one_le_rpow (by linarith) hKexp)
  have hKbound : (K : ℝ) ≤ (z : ℝ) ^ Kexp := Nat.floor_le (by positivity)
  have hdlog (d : ℕ) (hd : d ∈ D) :
      (z : ℝ) * w ^ 2 / 2 ≤ log d ∧ log d ≤ (z : ℝ) * (w ^ 2 + δ * w * log w) := by
    obtain ⟨_, _, hlo, hhi⟩ := hD d hd
    have hdpos : (0 : ℝ) < d := (by positivity : 0 < exp (w ^ 2 / 2) ^ z).trans_le hlo
    have h₁ := log_le_log (by positivity) hlo
    have h₂ := log_le_log hdpos hhi
    rw [log_pow, log_exp] at h₁ h₂
    constructor <;> linarith
  have hdH (d : ℕ) (hd : d ∈ D) : H < (d : ℝ) := by
    have hlo := (hdlog d hd).1
    have hwH := (le_max_left (log H + 2) _).trans ((le_max_right 3 _).trans
      ((le_max_right (2 * log 6) _).trans hw))
    have hH : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right ..)
    have hdpos : (0 : ℝ) < d := (by positivity : 0 < exp (w ^ 2 / 2) ^ z).trans_le (hD d hd).2.2.1
    apply (log_lt_log_iff hH hdpos).mp
    have hm := mul_le_mul_of_nonneg_right hzR (sq_nonneg w)
    nlinarith [sq_nonneg (w - 1)]
  have hgen : ∀ d ∈ D, ∃ k p : ℕ, k ∈ Icc 1 K ∧ k.Coprime B ∧ p.Prime ∧
      (p : ℤ) = d * k * ν + a := by
    intro d hd
    have hdpos : 0 < d := by
      have : (0 : ℝ) < H := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right ..)
      exact_mod_cast this.trans (hdH d hd)
    have hlo : a.natAbs < ν * d := by
      have h : (a.natAbs : ℝ) ≤ H := by
        have hh : (2 * a.natAbs : ℝ) ≤ H := (le_max_right ..).trans (le_max_left ..)
        linarith only [hh, Nat.cast_nonneg (α := ℝ) a.natAbs]
      exact (by exact_mod_cast h.trans_lt (hdH d hd) : a.natAbs < d).trans_le
        (Nat.le_mul_of_pos_left d hν)
    have hℓ : l₀ ≤ ν * d := by
      have h : (l₀ : ℝ) ≤ H := (le_max_left ..).trans (le_max_left ..)
      exact (by exact_mod_cast (h.trans_lt (hdH d hd)).le : l₀ ≤ d).trans
        (Nat.le_mul_of_pos_left d hν)
    have hcop' : Int.gcd a (ν * d : ℕ) = 1 := by
      apply gcd_eq_one_of_no_common_prime
      intro r hr hrd hra
      rcases hr.dvd_mul.mp hrd with h | h
      · have hh := Int.dvd_coe_gcd hra (Int.natCast_dvd_natCast.mpr h)
        rw [hcop] at hh
        exact hr.not_dvd_one (Int.natCast_dvd.mp hh)
      · have hrQ := prime_mem_of_dvd_prod (fun q hq => (hQ q hq).1) hr
          (h.trans (hD d hd).1)
        have har := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp hra)
        have hrl := haQ r hrQ
        omega
    have hdodd : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h
      have hq := prime_mem_of_dvd_prod (fun q hq => (hQ q hq).1) Nat.prime_two
        (h.trans (hD d hd).1)
      have := haQ 2 hq
      omega
    have hodd : Odd (a + (ν * d : ℕ)) := by
      push_cast
      obtain ⟨r, hr⟩ := hpar
      obtain ⟨k, hk⟩ := hdodd
      refine ⟨r + ν * k, ?_⟩
      have hk' : (d : ℤ) = 2 * k + 1 := by exact_mod_cast hk
      rw [hk']
      linarith
    obtain ⟨k, p, hk, hkc, hpp, hp, hkb⟩ := prime_with_coprime_multiplier
      (by linarith : 0 ≤ A) hbound a (ν * d) B hcop' hodd hlo hℓ hB
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    have hlogB := (log_le_log hBpos hBbound).trans_eq (log_rpow (by positivity) _)
    have hlogprod : log ((ν : ℝ) * d * B) ≤ (z : ℝ) ^ 3 := by
      rw [log_mul (by positivity) hBpos.ne', log_mul haν.ne' (by positivity)]
      have hCw := (le_max_right (log H + 2) _).trans ((le_max_right 3 _).trans
        ((le_max_right (2 * log 6) _).trans hw))
      have hww := mul_le_mul_of_nonneg_right hsmallW hwpos.le
      have hww' := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ z)
      have hCw' := mul_le_mul_of_nonneg_right hCw hwpos.le
      change C + log (2 * ν : ℝ) + 2 ≤ w at hCw
      change log (B : ℝ) ≤ C * w at hlogB
      change (C + log (2 * ν : ℝ) + 2) * w ≤ w * w at hCw'
      have hwwz := mul_le_mul_of_nonneg_right (sq_le_sq₀ hwpos.le (by positivity) |>.mpr hsmallZ)
        (show 0 ≤ (z : ℝ) from Nat.cast_nonneg _)
      nlinarith only [(hdlog d hd).2, hlogB, hww', hCw', hlog2ν, hlog2ν₀,
        mul_nonneg hlog2ν₀ (show 0 ≤ w - 1 by linarith), hwwz,
        hwpos.le, pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 3,
        mul_le_mul_of_nonneg_right (show 1 ≤ (z : ℝ) by linarith) (sq_nonneg w)]
    push_cast at hkb hp
    have hkz : (k : ℝ) ≤ (z : ℝ) ^ Kexp := calc
      _ ≤ 1 + (B : ℝ) * log ((ν : ℝ) * d * B) ^ A := hkb
      _ ≤ 1 + (z : ℝ) ^ C * ((z : ℝ) ^ (3 : ℝ)) ^ A := by
        rw [rpow_ofNat]
        have hlogpos : 0 ≤ log ((ν : ℝ) * d * B) := log_nonneg (by
          exact_mod_cast (Nat.mul_pos (Nat.mul_pos hν hdpos) (by omega : 0 < B)))
        exact add_le_add_right (mul_le_mul hBbound
          (rpow_le_rpow hlogpos hlogprod (show 0 ≤ A by linarith))
          (rpow_nonneg hlogpos _) (by positivity)) 1
      _ = 1 + (z : ℝ) ^ (C + 3 * A) := by
        rw [← rpow_mul (by positivity), ← rpow_add (by positivity)]
      _ ≤ (z : ℝ) ^ Kexp := by
        rw [show Kexp = (C + 3 * A) + 2 by rfl, rpow_add (by positivity) (C + 3 * A) 2,
          rpow_two]
        have h := one_le_rpow (show 1 ≤ (z : ℝ) by linarith) (show 0 ≤ C + 3 * A by linarith)
        have hh := mul_le_mul_of_nonneg_left (show 2 ≤ (z : ℝ) ^ 2 by nlinarith) (show 0 ≤
          (z : ℝ) ^ (C + 3 * A) by positivity)
        linarith
    refine ⟨k, p, mem_Icc.mpr ⟨hk, Nat.le_floor hkz⟩, hkc, hpp, ?_⟩
    linear_combination hp
  obtain ⟨k, hk, P, hPcard, hPcop, hP⟩ :=
    select_common_multiplier hν hK (fun k => k.Coprime B) hgen
  have hpcount : exp ((z : ℝ) * (w ^ 2 - (2 + 3 * δ) * w * log w)) ≤ (P.card : ℝ) := by
    have hzpos : (0 : ℝ) < z := by positivity
    have hQpos : (0 : ℝ) < Q.card := (exp_pos _).trans_le hQcard
    have hKpos : (0 : ℝ) < K := by positivity
    have hll := log_le_log (exp_pos _) hQcard
    rw [log_exp] at hll
    have hQz : z ≤ Q.card := by
      have h := (log_le_log_iff hzpos hQpos).mp (by
        have hh := mul_le_mul_of_nonneg_right hslow hwpos.le
        nlinarith only [hll, hh, mul_nonneg (show 0 ≤ w - 2 by linarith) hwpos.le])
      exact_mod_cast h
    have hlogK := (log_le_log hKpos hKbound).trans_eq (log_rpow hzpos _)
    have hδw : Kexp + 1 ≤ δ * log w := by
      have h := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hwlog)
      simpa [mul_comm] using h
    calc
      _ ≤ ((Q.card : ℝ) / z) ^ z / K := by
        rw [← exp_log (by positivity : (0 : ℝ) < ((Q.card : ℝ) / z) ^ z / K), exp_le_exp,
          log_div (by positivity) hKpos.ne', log_pow, log_div hQpos.ne' hzpos.ne']
        change (z : ℝ) * (w ^ 2 - (2 + 3 * δ) * w * log w) ≤
          (z : ℝ) * (log (Q.card : ℝ) - w) - log (K : ℝ)
        have hh := mul_le_mul_of_nonneg_right hδw hwpos.le
        have hh' := mul_le_mul_of_nonneg_left hh hzpos.le
        have hh'' := mul_le_mul_of_nonneg_left hll hzpos.le
        have hKz := mul_le_mul_of_nonneg_right (show 1 ≤ (z : ℝ) by linarith)
          (mul_nonneg hKexp hwpos.le)
        linarith only [hh', hh'', hKz, hlogK]
      _ ≤ (D.card : ℝ) / K := by
        rw [hDcard]
        exact div_le_div_of_nonneg_right (Nat.div_pow_le_choose hQz) hKpos.le
      _ ≤ _ := hPcard
  have hPne : P.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le hpcount)
  have hkpos := (mem_Icc.mp hk).1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkhi := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hKbound
  refine ⟨k, hkpos, hPcop hPne, hkhi, P, hpcount, ?_⟩
  intro p hp
  obtain ⟨hprime, d, hd, hpd⟩ := hP p hp
  obtain ⟨hddvd, hdcard, hdlo, _⟩ := hD d hd
  have hdpos : (0 : ℝ) < d := (by positivity : 0 < exp (w ^ 2 / 2) ^ z).trans_le hdlo
  have hpd' : (p : ℝ) = (d : ℝ) * k * ν + a := by exact_mod_cast hpd
  have habs : |(a : ℝ)| ≤ (d : ℝ) / 2 := by
    have hH : (2 * a.natAbs : ℝ) ≤ H := (le_max_right ..).trans (le_max_left ..)
    have hab : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hab]
    linarith [hdH d hd]
  have hdkν : (d : ℝ) ≤ (d : ℝ) * k * ν := by
    nth_rw 1 [← mul_one (d : ℝ)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hkpos) (by exact_mod_cast hν)) hdpos.le
  refine ⟨hprime, ⟨d, hddvd, hdcard, hpd⟩, ?_, ?_⟩
  · have hlo : (d : ℝ) / 2 ≤ p := by linarith [neg_abs_le (a : ℝ)]
    have hlog := log_le_log (by positivity) hlo
    rw [log_div hdpos.ne' (by norm_num)] at hlog
    have hh := mul_le_mul_of_nonneg_left (show 9 ≤ w ^ 2 by nlinarith)
      (show 0 ≤ (z : ℝ) by positivity)
    nlinarith only [hlog, (hdlog d hd).1, hzR, hh, log_two_lt_d9]
  · have hhi : (p : ℝ) ≤ (2 * ν) * d * k := by
      linarith only [hpd', habs, le_abs_self (a : ℝ), hdkν, hdpos]
    have hlog := log_le_log (by exact_mod_cast hprime.pos) hhi
    rw [log_mul (by positivity) hkR.ne', log_mul (by positivity) hdpos.ne'] at hlog
    have hlogk := (log_le_log hkR hkhi).trans_eq (log_rpow (by positivity : 0 < (z : ℝ)) _)
    have hδz := (div_le_iff₀ hδ).mp hzlarge
    have hh : log (2 * ν : ℝ) + Kexp * w ≤ δ * z * w * log w := by
      have h₁ := mul_le_mul_of_nonneg_right hδz hwpos.le
      have h₂ := mul_le_mul_of_nonneg_left hwl (by positivity : 0 ≤ (z : ℝ) * δ * w)
      have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ w by linarith) hlog2ν₀
      linarith only [h₁, h₂, h₃]
    linarith only [hlog, hlogk, (hdlog d hd).2, hh]

private theorem split_pool {Q : Finset ℕ} (hQ : 6 ≤ Q.card) :
    ∃ U V : Finset ℕ, Disjoint U V ∧ U ∪ V = Q ∧
      (Q.card : ℝ) / 3 ≤ U.card ∧ (Q.card : ℝ) / 3 ≤ V.card := by
  classical
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (Nat.div_le_self Q.card 2)
  refine ⟨U, Q \ U, disjoint_sdiff, union_sdiff_of_subset hU, ?_, ?_⟩
  · rw [hc, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (by omega : Q.card ≤ Q.card / 2 * 3)
  · rw [card_sdiff_of_subset hU, hc, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (by omega : Q.card ≤ (Q.card - Q.card / 2) * 3)

private theorem carmichael_mul_prod_le {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {K : ℕ} (hK : 0 < K) :
    ArithmeticFunction.carmichael ((∏ q ∈ Q, q) * K) ≤
      ArithmeticFunction.carmichael (∏ q ∈ Q, q) * K ^ 2 := by
  classical
  let U := Q.filter fun q => q ∣ K
  let V := Q.filter fun q => ¬ q ∣ K
  let u := ∏ q ∈ U, q
  let v := ∏ q ∈ V, q
  let L := ∏ q ∈ Q, q
  have hu : 0 < u := prod_pos fun q hq => (hQ q (mem_filter.mp hq).1).pos
  have hv : 0 < v := prod_pos fun q hq => (hQ q (mem_filter.mp hq).1).pos
  have hL : 0 < L := prod_pos fun q hq => (hQ q hq).pos
  have heq : u * v = L := prod_filter_mul_prod_filter_not Q (fun q => q ∣ K) id
  have hUK : u ∣ K := by
    apply prod_primes_dvd _ (fun q hq => (hQ q (mem_filter.mp hq).1).prime)
    exact fun q hq => (mem_filter.mp hq).2
  have hcop : Nat.Coprime v (u * K) := by
    apply coprime_of_prime_divisors
    intro q hq hqv hqd
    have hqV := prime_mem_of_dvd_prod (fun p hp => (hQ p (mem_filter.mp hp).1)) hq hqv
    exact (mem_filter.mp hqV).2 (hq.dvd_mul.mp hqd |>.elim (fun hd => hd.trans hUK) id)
  have hvm : ArithmeticFunction.carmichael v ≤ ArithmeticFunction.carmichael L :=
    Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _)
      (Nat.totient_pos.mpr hL))
      (ArithmeticFunction.carmichael_dvd (heq ▸ dvd_mul_left v u))
  change ArithmeticFunction.carmichael (L * K) ≤ ArithmeticFunction.carmichael L * K ^ 2
  have hLK : L * K = v * (u * K) := by rw [← heq, mul_comm u v, mul_assoc]
  rw [hLK, ArithmeticFunction.carmichael_mul hcop]
  have hK' : ArithmeticFunction.carmichael (u * K) ≤ u * K :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hu hK))
      (ArithmeticFunction.carmichael_dvd_totient _)).trans (Nat.totient_le _)
  have hpos (n : ℕ) (hn : 0 < n) : 0 < ArithmeticFunction.carmichael n :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _) (Nat.totient_pos.mpr hn)
  exact (Nat.lcm_le_mul (hpos _ hv) (hpos _ (Nat.mul_pos hu hK))).trans
    (Nat.mul_le_mul hvm (hK'.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hK hUK))))

private theorem short_length_of_log_bound {M D : ℕ} (hM : 0 < M)
    (hD : (ArithmeticFunction.carmichael M : ℝ) * log (M : ℝ) < D) :
    ∀ g : Fin D → (ZMod M)ˣ, ∃ U : Finset (Fin D), U.Nonempty ∧
      ∏ i ∈ U, g i = 1 := by
  classical
  let instNeZeroM : NeZero M := ⟨hM.ne'⟩
  let E := ArithmeticFunction.carmichael M
  have hE : 0 < E :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _) (Nat.totient_pos.mpr hM)
  have hEreal : (0 : ℝ) < E := by exact_mod_cast hE
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase : (0 : ℝ) ≤ 1 - 1 / E := by
    rw [sub_nonneg, div_le_one hEreal]
    exact_mod_cast hE
  have hp : (1 - (1 : ℝ) / E) ^ D ≤ exp (-(D : ℝ) / E) := calc
    _ ≤ (exp (-1 / E)) ^ D := by
      apply pow_le_pow_left₀ hbase
      have h := add_one_le_exp (-1 / (E : ℝ))
      rw [neg_div, neg_add_eq_sub] at h
      simpa only [neg_div] using h
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  have hsmall : (M.totient : ℝ) * (1 - 1 / E) ^ D < 1 := calc
    _ ≤ (M : ℝ) * exp (-(D : ℝ) / E) := by
      gcongr
      exact_mod_cast Nat.totient_le M
    _ = exp (log (M : ℝ) - (D : ℝ) / E) := by
      rw [sub_eq_add_neg, exp_add, exp_log hMreal, neg_div]
    _ < _ := by
      rw [← exp_zero, exp_lt_exp, sub_lt_zero]
      exact (lt_div_iff₀ hEreal).mpr (by simpa [E, mul_comm] using hD)
  intro g
  obtain ⟨U, _, hUne, hUprod⟩ := exists_short_product_one hE
    (fun u => ArithmeticFunction.pow_carmichael u) univ g (by simpa using hsmall)
  exact ⟨U, hUne, hUprod⟩

private theorem has_product_one_subfamily {M D : ℕ} {S : Finset ℕ}
    (hzero : ∀ g : Fin D → (ZMod M)ˣ, ∃ U : Finset (Fin D), U.Nonempty ∧
      ∏ i ∈ U, g i = 1)
    (hD : D ≤ S.card) (hunit : ∀ p ∈ S, IsUnit (p : ZMod M)) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ D ∧ ∏ p ∈ T, (p : ZMod M) = 1 := by
  classical
  obtain ⟨R, hRS, hRD⟩ := exists_subset_card_eq hD
  let e : Fin D ≃ R := (R.equivFinOfCardEq hRD).symm
  let g (i : Fin D) : (ZMod M)ˣ := (hunit (e i) (hRS (e i).property)).unit
  obtain ⟨U, hUne, hprod⟩ := hzero g
  let T := U.map (e.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨T, ?_, hUne.map, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_map.mp hp
    exact hRS (e i).property
  · rw [card_map]
    simpa using card_le_univ U
  · rw [prod_map]
    have h := congrArg (Units.coeHom (ZMod M)) hprod
    rw [map_prod, map_one] at h
    simpa [g] using h

private theorem log_product_bound {Q : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hex : 4 * x ≤ exp x) (hQ : ∀ q ∈ Q, 0 < q ∧ log (q : ℝ) ≤ 2 * x) :
    log (∏ q ∈ Q, (q : ℝ)) ≤ exp (3 * x) := by
  have he (q : ℕ) (hq : q ∈ Q) : (q : ℝ) ≤ exp (2 * x) := by
    rw [← exp_log (Nat.cast_pos.mpr (hQ q hq).1 : (0 : ℝ) < q), exp_le_exp]
    exact (hQ q hq).2
  have hc : (Q.card : ℝ) ≤ 2 * exp (2 * x) := calc
    _ ≤ (#(Iic ⌊exp (2 * x)⌋₊) : ℝ) := by
      exact_mod_cast card_le_card (fun q hq => mem_Iic.mpr (Nat.le_floor (he q hq)))
    _ ≤ exp (2 * x) + 1 := by
      rw [Nat.card_Iic, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (exp_pos (2 * x)).le]
    _ ≤ _ := by linarith [one_le_exp (by linarith : 0 ≤ 2 * x)]
  rw [log_prod (fun q hq => by exact_mod_cast (hQ q hq).1.ne')]
  calc
    _ ≤ ∑ _ ∈ Q, 2 * x := sum_le_sum fun q hq => (hQ q hq).2
    _ = (Q.card : ℝ) * (2 * x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * exp (2 * x)) * (2 * x) := by gcongr
    _ = exp (2 * x) * (4 * x) := by ring
    _ ≤ exp (2 * x) * exp x := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

private theorem eventually_log_sq_mul_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℕ in atTop, log (z : ℝ) ^ 2 ≤ c * z := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with z hz
  change ‖log (z : ℝ) ^ (2 : ℝ)‖ ≤ c * ‖(z : ℝ) ^ (1 : ℝ)‖ at hz
  simpa only [rpow_two, rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (z : ℝ))),
    Nat.abs_cast] using hz

private theorem coprime_prod_of_lt {Q : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hQ : ∀ q ∈ Q, q.Prime ∧ k < q) : Nat.Coprime (∏ q ∈ Q, q) k :=
  coprime_of_prime_divisors fun r hr hd =>
    Nat.not_dvd_of_pos_of_lt hk (hQ r (prime_mem_of_dvd_prod (fun q hq => (hQ q hq).1) hr hd)).2

private theorem coprime_shift_multiplier {a : ℤ} {d k ν p : ℕ}
    (hp : p.Prime) (ha₀ : a ≠ 0) (ha : a.natAbs < p) (he : (p : ℤ) = d * k * ν + a) :
    Nat.Coprime a.natAbs k := by
  apply coprime_of_prime_divisors
  intro r hr hra hrk
  have hrk' : (r : ℤ) ∣ (k : ℤ) := Int.natCast_dvd.mpr hrk
  have hrdvd : (r : ℤ) ∣ (p : ℤ) := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrk' _) _) (Int.natCast_dvd.mpr hra)
  have h := (Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd.mp hrdvd)
  exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha₀) ha) (h ▸ hra)

private theorem pool_assembly {a : ℤ} {ν k₁ k₂ k₃ P : ℕ}
    {Q₁ Q₂ S₁ S₂ : Finset ℕ}
    (hQ : Disjoint Q₁ Q₂) (hQ₁ : Q₁.Nonempty) (hQ₂ : Q₂.Nonempty)
    (hpr : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ k₁ < q ∧ k₂ < q)
    (hν : 0 < ν) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hkn₁ : k₁.Coprime ν) (hkn₂ : k₂.Coprime ν) (hkk : k₁.Coprime k₂)
    (hshift₁ : ∀ p ∈ S₁, p.Prime ∧ ∃ d : ℕ, 1 < d ∧ d ∣ (∏ q ∈ Q₁, q) ∧
      (p : ℤ) = d * k₁ * ν + a)
    (hshift₂ : ∀ p ∈ S₂, p.Prime ∧ ∃ d : ℕ, 1 < d ∧ d ∣ (∏ q ∈ Q₂, q) ∧
      (p : ℤ) = d * k₂ * ν + a)
    (hlarge : ∀ p ∈ S₁ ∪ S₂, ν * k₁ * k₂ * k₃ < p ∧ ∀ q ∈ Q₁ ∪ Q₂, q < p)
    (hPM : (P : ℤ) - a = ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * (ν * k₁ * k₂ * k₃) : ℕ)) :
    let M := (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * (ν * k₁ * k₂ * k₃)
    P ∉ S₁ ∧ P ∉ S₂ ∧ Disjoint S₁ S₂ ∧
      (∀ p ∈ S₁ ∪ S₂, p.Prime ∧ ((p : ℤ) - a) ∣ (M : ℤ) ∧
        (ν : ℤ) ∣ (p : ℤ) - a) ∧
      (∀ p ∈ S₁, ∀ q ∈ S₂, Int.gcd ((p : ℤ) - a) ((q : ℤ) - a) = ν) ∧
      (∀ p ∈ S₁ ∪ S₂, IsUnit (p : ZMod M)) := by
  classical
  let L₁ := ∏ q ∈ Q₁, q
  let L₂ := ∏ q ∈ Q₂, q
  let K := ν * k₁ * k₂ * k₃
  let M := L₁ * L₂ * K
  have hprime₁ : ∀ q ∈ Q₁, q.Prime := fun q hq => (hpr q (mem_union_left _ hq)).1
  have hprime₂ : ∀ q ∈ Q₂, q.Prime := fun q hq => (hpr q (mem_union_right _ hq)).1
  have hcop₁ : L₁.Coprime L₂ := coprime_prime_products hQ hprime₁ hprime₂
  have hLprod : (∏ q ∈ Q₁ ∪ Q₂, q) = L₁ * L₂ := prod_union hQ
  have hLpos (i : Finset ℕ) (hi : ∀ q ∈ i, q.Prime) : 0 < ∏ q ∈ i, q :=
    prod_pos fun q hq => (hi q hq).pos
  have hLgt (i : Finset ℕ) (hi : ∀ q ∈ i, q.Prime) (hne : i.Nonempty) :
      1 < ∏ q ∈ i, q := by
    obtain ⟨q, hq⟩ := hne
    exact (hi q hq).one_lt.trans_le
      (Nat.le_of_dvd (hLpos i hi) (dvd_prod_of_mem id hq))
  have hL₁ := hLgt Q₁ hprime₁ hQ₁
  have hL₂ := hLgt Q₂ hprime₂ hQ₂
  have hKn₁ : Nat.Coprime k₁ (ν * L₁ * L₂) := by
    rw [mul_assoc, ← hLprod]
    exact hkn₁.mul_right (coprime_prod_of_lt hk₁
      (fun q hq => ⟨(hpr q hq).1, (hpr q hq).2.1⟩)).symm
  have hKn₂ : Nat.Coprime k₂ (ν * L₁ * L₂) := by
    rw [mul_assoc, ← hLprod]
    exact hkn₂.mul_right (coprime_prod_of_lt hk₂
      (fun q hq => ⟨(hpr q hq).1, (hpr q hq).2.2⟩)).symm
  have hgcd (p : ℕ) (hp : p ∈ S₁) (q : ℕ) (hq : q ∈ S₂) :
      Int.gcd ((p : ℤ) - a) ((q : ℤ) - a) = ν := by
    obtain ⟨_, d₁, _, hd₁, hp'⟩ := hshift₁ p hp
    obtain ⟨_, d₂, _, hd₂, hq'⟩ := hshift₂ q hq
    exact int_gcd_sub_eq_of_eq_mul_mul_add a ν L₁ L₂ k₁ k₂ d₁ d₂
      hcop₁ hKn₁ hKn₂ hkk hd₁ hd₂ p q hp' hq'
  have hne {k L B : ℕ} (hk : 0 < k) (hL : 0 < L) (hB : 1 < B) (heq : M = L * B * k * ν)
      (d : ℕ) (hd : d ∣ L) (hp : (P : ℤ) = d * k * ν + a) : False := by
    have he : d * (k * ν) = (L * B) * (k * ν) := by
      rw [← Nat.cast_inj (R := ℤ)]
      push_cast
      have hPM' : (P : ℤ) - a = ((L * B * k * ν : ℕ) : ℤ) := heq ▸ hPM
      push_cast at hPM'
      linear_combination hPM' - hp
    have hdb := mul_right_cancel₀ (Nat.mul_pos hk hν).ne' he
    have hdle := Nat.le_of_dvd hL hd
    have hm := Nat.mul_lt_mul_of_pos_left hB hL
    omega
  have hP₁ : P ∉ S₁ := by
    intro h
    obtain ⟨_, d, _, hd, hp⟩ := hshift₁ P h
    apply hne hk₁ (by omega : 0 < L₁) (B := L₂ * k₂ * k₃) _ _ d hd hp
    · exact hL₂.trans_le ((Nat.le_mul_of_pos_right L₂ hk₂).trans (Nat.le_mul_of_pos_right _ hk₃))
    · dsimp [M, K]; ring
  have hP₂ : P ∉ S₂ := by
    intro h
    obtain ⟨_, d, _, hd, hp⟩ := hshift₂ P h
    apply hne hk₂ (by omega : 0 < L₂) (B := L₁ * k₁ * k₃) _ _ d hd hp
    · exact hL₁.trans_le ((Nat.le_mul_of_pos_right L₁ hk₁).trans (Nat.le_mul_of_pos_right _ hk₃))
    · dsimp [M, K]; ring
  have hdisj : Disjoint S₁ S₂ := by
    apply disjoint_left.mpr
    intro p hp₁ hp₂
    obtain ⟨_, d, hd, _, h⟩ := hshift₁ p hp₁
    have hh := hgcd p hp₁ p hp₂
    have heq : (p : ℤ) - a = (d * k₁ * ν : ℕ) := by push_cast; linarith
    rw [heq, Int.gcd_natCast_natCast, Nat.gcd_self] at hh
    have hd' : 1 < d * k₁ := hd.trans_le (Nat.le_mul_of_pos_right d hk₁)
    have hm := Nat.mul_lt_mul_of_pos_right hd' hν
    rw [one_mul] at hm
    omega
  have hνM : ν ∣ M := by
    refine ⟨L₁ * L₂ * k₁ * k₂ * k₃, ?_⟩
    dsimp [M, K]
    ring
  refine ⟨hP₁, hP₂, hdisj, ?_, hgcd, ?_⟩
  · intro p hp
    have hhelper {d k : ℕ} (hpp : p.Prime) (he : (p : ℤ) = d * k * ν + a)
        (hm : d * k * ν ∣ M) : p.Prime ∧ ((p : ℤ) - a) ∣ (M : ℤ) ∧
          (ν : ℤ) ∣ (p : ℤ) - a := by
      have he' : (p : ℤ) - a = (d * k * ν : ℕ) := by push_cast; linarith
      rw [he']
      exact ⟨hpp, Int.natCast_dvd.mpr hm, Int.natCast_dvd.mpr (dvd_mul_left _ _)⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨h, d, _, ⟨j, hj⟩, hd⟩ := hshift₁ p hp
      refine hhelper h hd ⟨j * L₂ * k₂ * k₃, ?_⟩
      dsimp [M, K]
      change L₁ = d * j at hj
      rw [hj]
      ring
    · obtain ⟨h, d, _, ⟨j, hj⟩, hd⟩ := hshift₂ p hp
      refine hhelper h hd ⟨j * L₁ * k₁ * k₃, ?_⟩
      dsimp [M, K]
      change L₂ = d * j at hj
      rw [hj]
      ring
  · intro p hp
    have hpp := (mem_union.mp hp).elim (fun h => (hshift₁ p h).1) (fun h => (hshift₂ p h).1)
    have hnd : ¬ p ∣ M := by
      intro h
      rcases hpp.dvd_mul.mp h with hL | hK
      · rw [← hLprod] at hL
        have hpQ := prime_mem_of_dvd_prod (fun q hq => (hpr q hq).1) hpp hL
        exact (lt_irrefl p) ((hlarge p hp).2 p hpQ)
      · exact Nat.not_dvd_of_pos_of_lt (by positivity : 0 < K) (hlarge p hp).1 hK
    exact (ZMod.isUnit_iff_coprime p M).mpr (hpp.coprime_iff_not_dvd.mpr hnd)

private theorem log_log_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℕ in atTop, log (log (z : ℝ)) ≤ c * log (z : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).bound hc
  filter_upwards [log_nat_atTop.eventually h, log_nat_atTop.eventually_ge_atTop 1] with z hz hw
  simp only [rpow_one, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hw)] at hz
  exact (le_abs_self _).trans hz

private theorem coprime_two_odd {k : ℕ} (hk : k.Coprime 2) : Odd k := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun h => Nat.prime_two.not_dvd_one (hk.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)

private structure CountingPools (a : ℤ) (ν z : ℕ) (δ : ℝ) where
  P : ℕ
  M : ℕ
  D : ℕ
  S : Finset ℕ
  T : Finset ℕ
  prime : P.Prime
  anchor_shift : (P : ℤ) - a = M
  dvd_modulus : ν ∣ M
  anchor_separate_left : P ∉ S
  anchor_separate_right : P ∉ T
  disjoint : Disjoint S T
  shifts : ∀ p ∈ S ∪ T, p.Prime ∧ ((p : ℤ) - a) ∣ (M : ℤ) ∧ (ν : ℤ) ∣ (p : ℤ) - a
  gcd_shifts : ∀ p ∈ S, ∀ q ∈ T, Int.gcd ((p : ℤ) - a) ((q : ℤ) - a) = ν
  short_product : ∀ g : Fin D → (ZMod M)ˣ, ∃ U : Finset (Fin D), U.Nonempty ∧
    ∏ i ∈ U, g i = 1
  units : ∀ p ∈ S ∪ T, IsUnit (p : ZMod M)
  right_nonempty : T.Nonempty
  right_length : T.card ≤ D
  right_product : ∏ p ∈ T, (p : ZMod M) = 1
  anchor_size : log P ≤ exp ((z : ℝ) / 20)
  short_length : (D : ℝ) ≤ exp (98 * (z : ℝ) / 100)
  left_size : exp ((z : ℝ) * (log z ^ 2 - (2 + 3 * δ) * log z * log (log z))) ≤ (S.card : ℝ)
  prime_size : ∀ p ∈ S ∪ T, log p ≤ (z : ℝ) * (log z ^ 2 + 2 * δ * log z * log (log z))

set_option maxHeartbeats 1000000 in
-- Combining both pools requires size estimates for their primes, products and multipliers.
private theorem counting_pools {A δ : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {l₀ : ℕ} (hbound : LeastPrimeBound A l₀) {a : ℤ} (ha : a ≠ 0)
    {ν : ℕ} (hν : 0 < ν) (hcop : Int.gcd a ν = 1) (hpar : Odd (a + ν)) :
    ∀ᶠ z : ℕ in atTop, Nonempty (CountingPools a ν z δ) := by
  classical
  let C₁ := 1 + 3 * A + 2
  let C₂ := (C₁ + 1) + 3 * A + 2
  let C := 4 + C₁ + C₂ + log (2 * ν)
  let H : ℝ := max (max (l₀ : ℝ) a.natAbs) (max 2 ν)
  have hνR : 1 ≤ (ν : ℝ) := by exact_mod_cast hν
  have hcν : 0 ≤ log (2 * ν : ℝ) := log_nonneg (by linarith)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; linarith
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; linarith
  have hC : 4 ≤ C := by dsimp [C]; linarith
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 2).trans_le
    ((le_max_left ..).trans (le_max_right ..))
  have hwtop := log_nat_atTop
  have hw2top : Tendsto (fun z : ℕ => log (z : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hwtop
  have hcexp := (isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / C by positivity)
  have hsq := eventually_log_sq_mul_le (1 / (100 * (A + 1) * C)) (by positivity)
  filter_upwards [auxiliary_pool hA hbound δ hδ,
    shift_pool hA hδ (show (0 : ℝ) ≤ 1 by norm_num) hbound ha hν hcop hpar,
    shift_pool hA hδ (show 0 ≤ C₁ + 1 by linarith) hbound ha hν hcop hpar,
    carmichael_prod_primes_eq_mul_add_one_le_exp A,
    hwtop.eventually_ge_atTop (max 10 (max (2 * (C₁ + C₂) + 1)
      (max (2 * log 6) (max (log 3 / δ) (log H + 1))))),
    log_log_small (1 / 20) (by norm_num),
    (tendsto_log_atTop.comp hwtop).eventually_ge_atTop 1,
    hw2top.eventually hcexp, hsq,
    eventually_ge_atTop (max 300 (2 * ν))] with z hzQ hzS hzT hzLam hw hslow hwlog hcexp hsq hz
  let w := log (z : ℝ)
  have hw10 : 10 ≤ w := (le_max_left ..).trans hw
  have hwpos : 0 < w := by linarith
  have hz300 : (300 : ℝ) ≤ z := by exact_mod_cast (le_max_left ..).trans hz
  have hzw : 0 < (z : ℝ) := by linarith only [hz300]
  change 1 ≤ log w at hwlog
  have hslow' : (2 + 3 * δ) * log w ≤ w / 4 := by
    change log w ≤ _ at hslow
    have h := mul_le_mul_of_nonneg_right (show 2 + 3 * δ ≤ 5 by linarith) (by linarith : 0 ≤ log w)
    linarith only [h, hslow]
  have hgrow : w ^ 2 / 2 ≤ w ^ 2 - (2 + 3 * δ) * w * log w := by
    nlinarith only [mul_le_mul_of_nonneg_right hslow' hwpos.le, sq_nonneg w]
  have hQlo (q : ℕ) (h : w ^ 2 - log 6 * w ≤ log q) : w ^ 2 / 2 ≤ log q := by
    have hw6 := (le_max_left (2 * log 6) _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hw))
    change 2 * log 6 ≤ w at hw6
    nlinarith only [h, mul_le_mul_of_nonneg_right hw6 hwpos.le]
  have hQhi (q : ℕ) (h : log q ≤ w ^ 2 + δ * w * log w) : log q ≤ 2 * w ^ 2 := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hslow' hwpos.le, sq_nonneg w,
      mul_nonneg (show 0 ≤ 2 + 2 * δ by linarith)
        (mul_nonneg hwpos.le (show 0 ≤ log w by linarith))]
  obtain ⟨j, hj, hjhi, Q, hQc, hQ⟩ := hzQ
  change exp (w ^ 2 - (2 + δ) * w * log w) ≤ (Q.card : ℝ) at hQc
  have hpr (q : ℕ) (hq : q ∈ Q) := (hQ q hq).1
  have hQcard : 6 ≤ Q.card := by
    have hh : 6 ≤ exp (w ^ 2 - (2 + δ) * w * log w) := by
      have hmul := mul_nonneg (mul_nonneg (show 0 ≤ 2 * δ by positivity) hwpos.le)
        (show 0 ≤ log w by linarith only [hwlog])
      have hsq' : 100 ≤ w ^ 2 := by nlinarith only [sq_nonneg (w - 10), hw10]
      linarith only [add_one_le_exp (w ^ 2 - (2 + δ) * w * log w), hgrow, hmul, hsq']
    exact_mod_cast hh.trans hQc
  obtain ⟨Q₁, Q₂, hdis, hQeq, hQ₁, hQ₂⟩ := split_pool hQcard
  have h₁sub : Q₁ ⊆ Q := hQeq ▸ subset_union_left
  have h₂sub : Q₂ ⊆ Q := hQeq ▸ subset_union_right
  have hlargeQ (U : Finset ℕ) (hU : (Q.card : ℝ) / 3 ≤ U.card) :
      exp (w ^ 2 - (2 + 2 * δ) * w * log w) ≤ (U.card : ℝ) := by
    apply le_trans _ (le_trans (div_le_div_of_nonneg_right hQc (by norm_num)) hU)
    rw [← exp_log (by norm_num : (0 : ℝ) < 3), ← exp_sub, exp_le_exp]
    have hh := (le_max_left (log 3 / δ) _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hw)))
    change log 3 / δ ≤ w at hh
    have hm := (div_le_iff₀ hδ).mp hh
    have hm' := mul_le_mul_of_nonneg_left hwlog (by positivity : 0 ≤ δ * w)
    linarith only [hm, hm']
  have hboundQ (U : Finset ℕ) (hU : U ⊆ Q) :
      ∀ q ∈ U, q.Prime ∧ w ^ 2 - log 6 * w ≤ log q ∧
        log q ≤ w ^ 2 + δ * w * log w :=
    fun q hq => ⟨hpr q (hU hq), (hQ q (hU hq)).2.2⟩
  have hB : (2 * ν : ℝ) ≤ z := by exact_mod_cast (le_max_right ..).trans hz
  have hν'' : 1 < 2 * ν := by omega
  obtain ⟨k₁, hk₁, hk₁c, hk₁z, S₁, hS₁, hS⟩ :=
    hzS Q₁ (hlargeQ _ hQ₁) (hboundQ _ h₁sub) (2 * ν) hν'' (by simpa using hB)
  have hB₂ : ((2 * ν * k₁ : ℕ) : ℝ) ≤ (z : ℝ) ^ (C₁ + 1) := by
    push_cast
    rw [rpow_add hzw, rpow_one, mul_comm ((z : ℝ) ^ C₁)]
    exact mul_le_mul hB hk₁z (by positivity) hzw.le
  obtain ⟨k₂, hk₂, hk₂c, hk₂z, S₂, hS₂, hT⟩ := hzT Q₂ (hlargeQ _ hQ₂)
    (hboundQ _ h₂sub) (2 * ν * k₁) (hν''.trans_le (Nat.le_mul_of_pos_right _ hk₁)) hB₂
  have hS₁ne : S₁.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le hS₁)
  have hS₂ne : S₂.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le hS₂)
  have hQ₁ne : Q₁.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le (hlargeQ _ hQ₁))
  have hQ₂ne : Q₂.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le (hlargeQ _ hQ₂))
  have hQne : Q.Nonempty := ⟨hQ₁ne.choose, h₁sub hQ₁ne.choose_spec⟩
  have hQh (q : ℕ) (hq : q ∈ Q) : H < (q : ℝ) := by
    have hh := (le_max_right (log 3 / δ) _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hw)))
    change log H + 1 ≤ w at hh
    apply (log_lt_log_iff hH (Nat.cast_pos.mpr (hpr q hq).pos)).mp
    have hlo := hQlo q (hQ q hq).2.2.1
    nlinarith only [hh, hlo, sq_nonneg (w - 1)]
  have hQtwo (q : ℕ) (hq : q ∈ Q) : 2 < q := by
    exact_mod_cast (((le_max_left (2 : ℝ) (ν : ℝ)).trans (le_max_right ..)).trans_lt (hQh q hq))
  have hklog (k : ℕ) (hk : 0 < k) (B : ℝ) (hb : (k : ℝ) ≤ (z : ℝ) ^ B) :
      log k ≤ B * w := (log_le_log (Nat.cast_pos.mpr hk) hb).trans_eq (log_rpow hzw _)
  have hk₁log := hklog k₁ hk₁ C₁ hk₁z
  have hk₂log := hklog k₂ hk₂ C₂ hk₂z
  have hkbound (q : ℕ) (hq : q ∈ Q) (k : ℕ) (hk : 0 < k) (B : ℝ)
      (hB : B ≤ C₁ + C₂) (hlog : log (k : ℝ) ≤ B * w) : k < q := by
    have hww := (le_max_left (2 * (C₁ + C₂) + 1) _).trans ((le_max_right _ _).trans hw)
    change 2 * (C₁ + C₂) + 1 ≤ w at hww
    have hlo := hQlo q (hQ q hq).2.2.1
    rw [← Nat.cast_lt (α := ℝ)]
    apply (log_lt_log_iff (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (hpr q hq).pos)).mp
    nlinarith only [hlo, hlog,
      mul_le_mul_of_nonneg_right (hB.trans (by linarith : C₁ + C₂ ≤ (w - 1) / 2)) hwpos.le, hwpos]
  let L := ∏ q ∈ Q, q
  have hL : 0 < L := prod_pos fun q hq => (hpr q hq).pos
  have hLbig : H < (L : ℝ) :=
    (hQh _ hQne.choose_spec).trans_le
      (by exact_mod_cast Nat.le_of_dvd hL (dvd_prod_of_mem id hQne.choose_spec))
  have hlogL : log (L : ℝ) ≤ exp (3 * w ^ 2) := by
    dsimp only [L]
    rw [Nat.cast_prod]
    have hCex : C * w ^ 2 ≤ exp (w ^ 2) := by
      change ‖(w ^ 2) ^ (1 : ℕ)‖ ≤ 1 / C * ‖exp (1 * w ^ 2)‖ at hcexp
      simp only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg w),
        abs_of_pos (exp_pos _)] at hcexp
      have h : w ^ 2 * C ≤ exp (w ^ 2) := (le_div_iff₀ (by linarith : 0 < C)).mp
        (by simpa [div_eq_mul_inv, mul_comm] using hcexp)
      linarith only [h]
    exact log_product_bound (by nlinarith [sq_nonneg (w - 1)])
      ((mul_le_mul_of_nonneg_right hC (sq_nonneg w)).trans hCex)
      (fun q hq => ⟨(hpr q hq).pos, hQhi q (hQ q hq).2.2.2⟩)
  let M₀ := L * (ν * k₁ * k₂)
  have hM₀ : 0 < M₀ := by positivity
  have hMlarge : H < (M₀ : ℝ) := hLbig.trans_le
    (by exact_mod_cast Nat.le_mul_of_pos_right L (Nat.mul_pos (Nat.mul_pos hν hk₁) hk₂))
  have hkb (k : ℕ) (hk : 0 < k) (S : Finset ℕ) (hs : S.Nonempty)
      (hS : ∀ p ∈ S, p.Prime ∧ (∃ d : ℕ, (p : ℤ) = d * k * ν + a) ∧
        (z : ℝ) * w ^ 2 / 3 ≤ log p) : Nat.Coprime a.natAbs k := by
    obtain ⟨p, hp⟩ := hs
    obtain ⟨hprime, ⟨d, hd⟩, hpbig⟩ := hS p hp
    have hpa : (a.natAbs : ℝ) < p := by
      have h : log H < log (p : ℝ) := by
        have hh := (le_max_right (log 3 / δ) _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hw)))
        change log H + 1 ≤ w at hh
        nlinarith only [hh, hpbig, sq_nonneg (w - 1),
          mul_le_mul_of_nonneg_right hz300 (sq_nonneg w)]
      exact ((le_max_right ..).trans (le_max_left ..)).trans_lt
        ((log_lt_log_iff hH (Nat.cast_pos.mpr hprime.pos)).mp h)
    exact coprime_shift_multiplier hprime ha (by exact_mod_cast hpa) hd
  have hcopν : a.natAbs.Coprime ν := by simpa [Int.gcd_eq_natAbs, Nat.Coprime] using hcop
  have hcopL : Nat.Coprime a.natAbs L := (coprime_prod_of_lt (Int.natAbs_pos.mpr ha)
    (fun q hq => ⟨hpr q hq, by
      exact_mod_cast ((le_max_right ..).trans (le_max_left ..)).trans_lt (hQh q hq)⟩)).symm
  have hkac₁ := hkb k₁ hk₁ S₁ hS₁ne fun p hp => by
    obtain ⟨hpr, ⟨d, _, _, hd⟩, hlo, _⟩ := hS p hp
    exact ⟨hpr, ⟨d, hd⟩, hlo⟩
  have hkac₂ := hkb k₂ hk₂ S₂ hS₂ne fun p hp => by
    obtain ⟨hpr, ⟨d, _, _, hd⟩, hlo, _⟩ := hT p hp
    exact ⟨hpr, ⟨d, hd⟩, hlo⟩
  have hM₀c : Int.gcd a M₀ = 1 := by
    have h := hcopL.mul_right ((hcopν.mul_right hkac₁).mul_right hkac₂)
    change Nat.gcd a.natAbs M₀ = 1
    exact h
  have hko₁ := coprime_two_odd (hk₁c.coprime_dvd_right (dvd_mul_right 2 ν))
  have hko₂ := coprime_two_odd
    (hk₂c.coprime_dvd_right ((dvd_mul_right 2 ν).trans (dvd_mul_right _ k₁)))
  have hoddL := odd_prod_prime_of_lt (fun q hq => ⟨hpr q hq, hQtwo q hq⟩)
  have hoddM₀ : Odd (a + M₀) := by
    have hodd : Odd (L * k₁ * k₂) := (hoddL.mul hko₁).mul hko₂
    obtain ⟨u, hu⟩ := hpar
    obtain ⟨v, hv⟩ := hodd
    have hv' : (L : ℤ) * k₁ * k₂ = 2 * v + 1 := by exact_mod_cast hv
    refine ⟨u + ν * v, ?_⟩
    dsimp [M₀]
    linear_combination hu + (ν : ℤ) * hv'
  obtain ⟨k₃, P, hk₃, _, hP, hPM₀, hk₃b⟩ := prime_with_coprime_multiplier
    (by linarith : 0 ≤ A) hbound a M₀ 2 hM₀c hoddM₀
    (by exact_mod_cast ((le_max_right ..).trans (le_max_left ..)).trans_lt hMlarge)
    (by exact_mod_cast ((le_max_left ..).trans (le_max_left ..)).trans hMlarge.le) (by decide)
  let K := ν * k₁ * k₂ * k₃
  let M := L * K
  have hM : 0 < M := by positivity
  have hPM : (P : ℤ) - a = M := by
    dsimp only [M, K]
    simp only [M₀] at hPM₀
    push_cast at hPM₀ ⊢
    linear_combination hPM₀
  have hBpos : 0 < (M₀ : ℝ) * 2 := by positivity
  have hklogsum : log (2 * ν : ℝ) + log (k₁ : ℝ) + log (k₂ : ℝ) ≤ C * w ^ 2 := by
    have hww : 1 ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 1)]
    have hwle : w ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 1)]
    have hm := mul_le_mul_of_nonneg_right
      (show C₁ + C₂ + log (2 * ν) ≤ C by dsimp [C]; linarith) (sq_nonneg w)
    nlinarith only [hk₁log, hk₂log, hm, mul_le_mul_of_nonneg_left hww hcν,
      mul_le_mul_of_nonneg_left hwle (show 0 ≤ C₁ + C₂ by linarith)]
  have hsq' : C * w ^ 2 ≤ (z : ℝ) / (100 * (A + 1)) := by
    change w ^ 2 ≤ _ at hsq
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C by linarith)
    convert h using 1
    field_simp
  have hexpw : C * w ^ 2 ≤ exp (w ^ 2) := by
    change ‖(w ^ 2) ^ (1 : ℕ)‖ ≤ 1 / C * ‖exp (1 * w ^ 2)‖ at hcexp
    simp only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg w),
      abs_of_pos (exp_pos _)] at hcexp
    have h : w ^ 2 * C ≤ exp (w ^ 2) := (le_div_iff₀ (by linarith : 0 < C)).mp
      (by simpa [div_eq_mul_inv, mul_comm] using hcexp)
    linarith only [h]
  have hlogM₀ : log ((M₀ : ℝ) * 2) ≤ exp ((z : ℝ) / (100 * (A + 1))) := by
    have heq : (M₀ : ℝ) * 2 = (L : ℝ) * ((2 * ν : ℝ) * k₁ * k₂) := by
      dsimp [M₀]; push_cast; ring
    rw [heq, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    calc
      _ ≤ exp (3 * w ^ 2) + exp (w ^ 2) := by linarith only [hlogL, hklogsum, hexpw]
      _ ≤ exp (4 * w ^ 2) := by
        have h₁ : exp (w ^ 2) ≤ exp (3 * w ^ 2) := by gcongr; linarith [sq_nonneg w]
        have h₂ : 2 ≤ exp (w ^ 2) := by
          nlinarith only [add_one_le_exp (w ^ 2), sq_nonneg (w - 1), hw10]
        rw [show 4 * w ^ 2 = 3 * w ^ 2 + w ^ 2 by ring, exp_add]
        nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (exp_pos (3 * w ^ 2)).le]
      _ ≤ _ := exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hC (sq_nonneg w)).trans hsq')
  push_cast at hk₃b
  have hk₃log : log (k₃ : ℝ) ≤ (z : ℝ) / 50 := by
    let y := (z : ℝ) / (100 * (A + 1))
    have hy : 0 ≤ y := by positivity
    have h₃ : (k₃ : ℝ) ≤ 3 * exp (A * y) := calc
      _ ≤ 1 + 2 * log ((M₀ : ℝ) * 2) ^ A := hk₃b
      _ ≤ 1 + 2 * (exp y) ^ A := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact rpow_le_rpow (log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₀ * 2)))
          hlogM₀ (by linarith)
      _ ≤ _ := by
        rw [← exp_mul]
        have hh := one_le_exp (mul_nonneg (show 0 ≤ A by linarith) hy)
        rw [mul_comm y A]
        linarith only [hh]
    have hlog := log_le_log (Nat.cast_pos.mpr hk₃) h₃
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hlog
    have hAy : A * y ≤ (z : ℝ) / 100 := by
      dsimp [y]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]
      nlinarith only [hzw.le]
    have hlog3 : log 3 ≤ (z : ℝ) / 100 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hz300]
    linarith only [hlog, hAy, hlog3]
  have hsmall : (z : ℝ) / (100 * (A + 1)) ≤ (z : ℝ) / 100 := by
    gcongr
    linarith
  have hlogK : log (K : ℝ) ≤ (z : ℝ) / 20 := by
    dsimp [K]
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    have hh : log (ν : ℝ) ≤ log (2 * ν) := log_le_log (by positivity) (by linarith)
    linarith only [hh, hklogsum, hsq', hsmall, hk₃log, hzw.le]
  have hlog2M : log (2 * (M : ℝ)) ≤ exp ((z : ℝ) / 20) := by
    have heq : 2 * (M : ℝ) = (M₀ : ℝ) * 2 * k₃ := by
      dsimp [M, M₀, K]; push_cast; ring
    rw [heq, log_mul hBpos.ne' (by positivity)]
    have hlog := hlogM₀.trans (exp_le_exp.mpr hsmall)
    have hE := one_le_exp (by positivity : 0 ≤ (z : ℝ) / 100)
    have hex := mul_le_mul_of_nonneg_left (add_one_le_exp ((z : ℝ) / 25))
      (exp_pos ((z : ℝ) / 100)).le
    rw [← exp_add] at hex
    have he : (z : ℝ) / 100 + (z : ℝ) / 25 = (z : ℝ) / 20 := by ring
    rw [he] at hex
    nlinarith only [hlog, hk₃log, hex,
      mul_le_mul_of_nonneg_right hE (show 0 ≤ (z : ℝ) / 25 by positivity), hzw.le]
  have hPsize : log P ≤ exp ((z : ℝ) / 20) := by
    apply (log_le_log (Nat.cast_pos.mpr hP.pos) _).trans hlog2M
    have hM₀M : M₀ ≤ M := by
      have hh : M = M₀ * k₃ := by dsimp [M₀, M, K]; ring
      exact hh ▸ Nat.le_mul_of_pos_right M₀ hk₃
    have hMbig : (a.natAbs : ℝ) ≤ M := ((le_max_right ..).trans (le_max_left ..)).trans
      (hMlarge.le.trans (Nat.cast_le.mpr hM₀M))
    have haabs : (a : ℝ) ≤ (a.natAbs : ℝ) := calc
      _ ≤ |(a : ℝ)| := le_abs_self _
      _ = _ := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hp' : (P : ℝ) - a = M := by exact_mod_cast hPM
    linarith only [hp', hMbig, haabs]
  have hlogM : log (M : ℝ) ≤ exp ((z : ℝ) / 20) :=
    (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) M])).trans hlog2M
  have hcarm : (ArithmeticFunction.carmichael M : ℝ) ≤ exp (9 * (z : ℝ) / 10) := calc
    _ ≤ (ArithmeticFunction.carmichael L : ℝ) * (K : ℝ) ^ 2 := by
      exact_mod_cast carmichael_mul_prod_le hpr (by positivity : 0 < K)
    _ ≤ exp (4 * (z : ℝ) / 5) * (exp ((z : ℝ) / 20)) ^ 2 := by
      gcongr
      · exact hzLam j hj hjhi Q (fun q hq => ⟨hpr q hq, (hQ q hq).2.1⟩)
      · rw [← exp_log (by positivity : (0 : ℝ) < K), exp_le_exp]
        exact hlogK
    _ = _ := by rw [pow_two, ← exp_add, ← exp_add]; congr 1; ring
  let D := ⌈exp (97 * (z : ℝ) / 100)⌉₊
  have hDlow : exp (97 * (z : ℝ) / 100) ≤ (D : ℝ) := Nat.le_ceil _
  have hDhi : (D : ℝ) ≤ exp (98 * (z : ℝ) / 100) := by
    have ht := Nat.ceil_lt_add_one (exp_pos (97 * (z : ℝ) / 100)).le
    have h₁ : 1 ≤ exp (97 * (z : ℝ) / 100) := one_le_exp (by positivity)
    have h₂ : 2 ≤ exp ((z : ℝ) / 100) := by linarith only [add_one_le_exp ((z : ℝ) / 100), hz300]
    rw [show 98 * (z : ℝ) / 100 = 97 * (z : ℝ) / 100 + z / 100 by ring, exp_add]
    change (D : ℝ) < _ at ht
    linarith only [ht, h₁, mul_le_mul_of_nonneg_left h₂ (exp_pos (97 * (z : ℝ) / 100)).le]
  have hDgood : (ArithmeticFunction.carmichael M : ℝ) * log (M : ℝ) < D := calc
    _ ≤ exp (9 * (z : ℝ) / 10) * exp ((z : ℝ) / 20) :=
      mul_le_mul hcarm hlogM (log_nonneg (by exact_mod_cast hM)) (exp_pos _).le
    _ < exp (97 * (z : ℝ) / 100) := by rw [← exp_add, exp_lt_exp]; linarith only [hzw]
    _ ≤ _ := hDlow
  have hzero := short_length_of_log_bound hM hDgood
  have hshift {Q' S : Finset ℕ} {k : ℕ}
      (hS : ∀ p ∈ S, p.Prime ∧ (∃ d : ℕ, d ∣ ∏ q ∈ Q', q ∧ d.primeFactors.card = z ∧
        (p : ℤ) = d * k * ν + a) ∧ (z : ℝ) * w ^ 2 / 3 ≤ log p ∧
        log p ≤ (z : ℝ) * (w ^ 2 + 2 * δ * w * log w)) :
      ∀ p ∈ S, p.Prime ∧ ∃ d : ℕ, 1 < d ∧ d ∣ (∏ q ∈ Q', q) ∧
        (p : ℤ) = d * k * ν + a := by
    intro p hp
    obtain ⟨hpr, ⟨d, hddvd, hdcard, he⟩, _⟩ := hS p hp
    have hd : 1 < d := by
      by_contra! hh
      have hz' : 300 ≤ z := (le_max_left ..).trans hz
      rcases (show d = 0 ∨ d = 1 by omega) with h | h <;> simp [h] at hdcard <;> omega
    exact ⟨hpr, d, hd, hddvd, he⟩
  have hfast (p : ℕ) (hp : p ∈ S₁ ∪ S₂) :
      p.Prime ∧ (z : ℝ) * w ^ 2 / 3 ≤ log p ∧
        log p ≤ (z : ℝ) * (w ^ 2 + 2 * δ * w * log w) := by
    rcases mem_union.mp hp with hs | ht
    · exact ⟨(hS p hs).1, (hS p hs).2.2⟩
    · exact ⟨(hT p ht).1, (hT p ht).2.2⟩
  have hbig : ∀ p ∈ S₁ ∪ S₂, K < p ∧ ∀ q ∈ Q₁ ∪ Q₂, q < p := by
    intro p hp
    have hplo := (hfast p hp).2.1
    have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr (hfast p hp).1.pos
    constructor
    · rw [← Nat.cast_lt (α := ℝ)]
      apply (log_lt_log_iff (by positivity) hpp).mp
      have hw_sq : 1 ≤ w ^ 2 := by nlinarith only [sq_nonneg (w - 1), hw10]
      nlinarith only [hlogK, hplo, hzw, mul_le_mul_of_nonneg_left hw_sq hzw.le]
    · intro q hq
      rw [hQeq] at hq
      rw [← Nat.cast_lt (α := ℝ)]
      apply (log_lt_log_iff (Nat.cast_pos.mpr (hpr q hq).pos) hpp).mp
      nlinarith only [hQhi q (hQ q hq).2.2.2, hplo, hwpos,
        mul_le_mul_of_nonneg_right hz300 (sq_nonneg w), sq_pos_of_pos hwpos]
  have hLsplit : (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) = L := by
    rw [← prod_union hdis, hQeq]
  have hPM' : (P : ℤ) - a =
      ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * (ν * k₁ * k₂ * k₃) : ℕ) := by
    rw [hLsplit]
    exact hPM
  have hkν₁ := hk₁c.coprime_dvd_right (dvd_mul_left ν 2)
  have hkν₂ := hk₂c.coprime_dvd_right ((dvd_mul_left ν 2).trans (dvd_mul_right _ k₁))
  have hkk := (hk₂c.coprime_dvd_right (dvd_mul_left k₁ (2 * ν))).symm
  obtain ⟨hPS, hPT, hST, hshifts, hgcd, hu⟩ := pool_assembly hdis hQ₁ne hQ₂ne
    (fun q hq => by
      rw [hQeq] at hq
      exact ⟨hpr q hq, hkbound q hq k₁ hk₁ C₁ (by linarith) hk₁log,
        hkbound q hq k₂ hk₂ C₂ (by linarith) hk₂log⟩)
    hν hk₁ hk₂ hk₃ hkν₁ hkν₂ hkk (hshift hS) (hshift hT) hbig hPM'
  rw [hLsplit] at hshifts hu
  have hD₂ : D ≤ S₂.card := by
    have ht : 98 * (z : ℝ) / 100 ≤ (z : ℝ) * (w ^ 2 - (2 + 3 * δ) * w * log w) := by
      have hw' : 2 ≤ w ^ 2 := by nlinarith only [sq_nonneg (w - 1), hw10]
      nlinarith only [mul_le_mul_of_nonneg_left hgrow hzw.le,
        mul_le_mul_of_nonneg_left hw' hzw.le, hzw.le]
    exact_mod_cast hDhi.trans ((exp_le_exp.mpr ht).trans hS₂)
  obtain ⟨T, hTsub, hTne, hTcard, hTprod⟩ := has_product_one_subfamily hzero hD₂
    (fun p hp => hu p (mem_union_right _ hp))
  have hνM : ν ∣ M := by
    dsimp only [M, K]
    exact (dvd_mul_right ν k₁).trans
      ((dvd_mul_right _ k₂).trans ((dvd_mul_right _ k₃).trans (dvd_mul_left _ L)))
  have hsub := union_subset_union (Subset.rfl : S₁ ⊆ S₁) hTsub
  exact ⟨⟨P, M, D, S₁, T, hP, hPM, hνM, hPS, (fun hp => hPT (hTsub hp)),
    hST.mono_right hTsub, (fun p hp => hshifts p (hsub hp)),
    (fun p hp q hq => hgcd p hp q (hTsub hq)), hzero, (fun p hp => hu p (hsub hp)),
    hTne, hTcard, hTprod, hPsize, hDhi, hS₁, (fun p hp => (hfast p (hsub hp)).2.2)⟩⟩

set_option maxHeartbeats 1000000 in
-- The floor and iterated-log estimates require several polynomial inequality calculations.
private theorem asymptotic_count_nonzero {A : ℝ} (hA : 2 ≤ A) {l₀ : ℕ}
    (hbound : LeastPrimeBound A l₀) {a : ℤ} (ha : a ≠ 0) {ν : ℕ}
    (hν : 0 < ν) (hcop : Int.gcd a ν = 1) (hpar : Odd (a + ν)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (1 - (2 + ε) * log (log (log (log X))) / log (log (log X))) ≤
        ((counted a ν X).ncard : ℝ) := by
  classical
  let δ := min (ε / 16) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1 / 16 := min_le_right _ _
  have hδe : 16 * δ ≤ ε := by linarith only [min_le_left (ε / 16) (1 / 16)]
  let zf (X : ℝ) : ℕ := ⌊log (log X)⌋₊
  have hf : Tendsto zf atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  have hsmall := (isLittleO_pow_exp_pos_mul_atTop 4 (by norm_num : (0 : ℝ) < 1 / 50)).bound
    (show 0 < δ / 5 by positivity)
  filter_upwards [hf.eventually (counting_pools hA hδ (by linarith) hbound ha hν hcop hpar),
    hf.eventually (log_log_small (1 / 20) (by norm_num)),
    hf.eventually (log_nat_atTop.eventually_ge_atTop (max 10 (2 / δ))),
    hf.eventually ((tendsto_log_atTop.comp log_nat_atTop).eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp hf).eventually hsmall,
    hf.eventually_ge_atTop 300, eventually_gt_atTop (exp 1)] with X hp hslow hv hv₂ hsmall hz hX
  obtain ⟨pools⟩ := hp
  let z := zf X
  let L := log X
  let v := log (z : ℝ)
  let s := log v / v
  let B := (z : ℝ) * (v ^ 2 + 2 * δ * v * log v)
  let R := (z : ℝ) * (v ^ 2 - (2 + 3 * δ) * v * log v)
  have hXpos : 0 < X := (exp_pos _).trans hX
  have hL : 1 < L := by
    dsimp [L]
    rw [← log_exp 1]
    exact log_lt_log (exp_pos _) hX
  have hzR : (300 : ℝ) ≤ z := by exact_mod_cast hz
  have hzpos : (0 : ℝ) < z := by linarith
  have hv10 : 10 ≤ v := (le_max_left ..).trans hv
  have hvpos : 0 < v := by linarith
  have hLv : (z : ℝ) ≤ log L := Nat.floor_le (log_nonneg hL.le)
  have hLv' : log L ≤ (z : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hLlow : exp (z : ℝ) ≤ L := by
    rw [← exp_log (by linarith : 0 < L), exp_le_exp]
    exact hLv
  have hLhi : L ≤ exp ((z : ℝ) + 1) := by
    rw [← exp_log (by linarith : 0 < L), exp_le_exp]
    exact hLv'
  change log v ≤ 1 / 20 * v at hslow
  change 1 ≤ log v at hv₂
  have hδv : 2 ≤ δ * v := by
    have hh := (le_max_right ..).trans hv
    exact ((div_le_iff₀ hδ).mp hh).trans_eq (mul_comm ..)
  have hs : 0 < s := div_pos (by linarith) hvpos
  have hshi : s ≤ 1 / 20 := (div_le_iff₀ hvpos).mpr (by linarith only [hslow])
  have hvz : v ≤ (z : ℝ) := (log_le_sub_one_of_pos hzpos).trans (by linarith)
  have hslo : 1 / (z : ℝ) ≤ s := by
    exact div_le_div_of_nonneg_left zero_le_one hvpos hvz |>.trans
      (div_le_div_of_nonneg_right hv₂ hvpos.le)
  have hR : 2 * z ≤ R := by
    have h := mul_le_mul_of_nonneg_right hslow hvpos.le
    have hδ' := mul_le_mul_of_nonneg_right (show 2 + 3 * δ ≤ 5 by linarith)
      (mul_nonneg hvpos.le (show 0 ≤ log v by linarith))
    have hw : 100 ≤ v ^ 2 := by nlinarith only [hv10, sq_nonneg (v - 10)]
    dsimp [R]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ v ^ 2 - (2 + 3 * δ) * v * log v by
      nlinarith only [h, hδ', hw]) hzpos.le]
  have hBlo : (z : ℝ) * v ^ 2 ≤ B := by
    dsimp [B]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hzpos.le
  have hB : 1 ≤ B := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ v ^ 2 by nlinarith [sq_nonneg (v - 1)]) hzpos.le
    linarith only [hzR, h, hBlo]
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hBhi : B ≤ 2 * (z : ℝ) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hslow hvpos.le
    have hδ' := mul_le_mul_of_nonneg_right (show 2 * δ ≤ 1 by linarith)
      (mul_nonneg hvpos.le (show 0 ≤ log v by linarith))
    have hsq := (sq_le_sq₀ hvpos.le hzpos.le).mpr hvz
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left (show v ^ 2 + 2 * δ * v * log v ≤ 2 * (z : ℝ) ^ 2 by
      nlinarith only [hh, hδ', hsq, sq_nonneg v]) hzpos.le]
  have hsmall' : 5 * (z : ℝ) ^ 4 ≤ δ * exp ((z : ℝ) / 50) := by
    change ‖(z : ℝ) ^ (4 : ℕ)‖ ≤ (δ / 5) * ‖exp (1 / 50 * (z : ℝ))‖ at hsmall
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hzpos.le _),
      abs_of_pos (exp_pos _)] at hsmall
    rw [show 1 / 50 * (z : ℝ) = (z : ℝ) / 50 by ring] at hsmall
    linarith only [hsmall]
  have hover : log (pools.P : ℝ) + ((pools.D : ℝ) + 1) * B ≤ δ * s * L := calc
    _ ≤ exp (98 * (z : ℝ) / 100) + (2 * exp (98 * (z : ℝ) / 100)) * (2 * (z : ℝ) ^ 3) := by
      have hPe : exp ((z : ℝ) / 20) ≤ exp (98 * (z : ℝ) / 100) :=
        exp_le_exp.mpr (by linarith only [hzpos])
      have hD := pools.short_length
      have he : 1 ≤ exp (98 * (z : ℝ) / 100) := one_le_exp (by positivity)
      exact add_le_add (pools.anchor_size.trans hPe) (mul_le_mul (by linarith only [hD, he])
        hBhi hBpos.le (by positivity))
    _ ≤ (5 * (z : ℝ) ^ 4 * exp (98 * (z : ℝ) / 100)) / z := by
      apply (le_div_iff₀ hzpos).mpr
      have hz₃ : 1 ≤ (z : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hz₃
        (mul_nonneg hzpos.le (exp_pos (98 * (z : ℝ) / 100)).le)]
    _ ≤ δ / (z : ℝ) * exp (z : ℝ) := by
      rw [show δ / (z : ℝ) * exp (z : ℝ) = δ * exp (z : ℝ) / z by ring]
      apply div_le_div_of_nonneg_right _ hzpos.le
      calc
        _ ≤ (δ * exp ((z : ℝ) / 50)) * exp (98 * (z : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hsmall' (exp_pos _).le
        _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hslo hδ.le) hLlow (exp_pos _).le
        (mul_nonneg hδ.le hs.le)
  have hPnonneg : 0 ≤ log (pools.P : ℝ) := log_nonneg (by exact_mod_cast pools.prime.one_lt.le)
  have hover' : ((pools.D : ℝ) + 1) * B ≤ δ * s * L := by linarith only [hover, hPnonneg]
  have hρ : 0 < 1 - 2 * δ * s := by
    nlinarith only [mul_le_mul hδ₁ hshi hs.le (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  let tt := (1 - δ * s) * L / B
  let t := ⌊tt⌋₊
  have htt : 0 < tt := by
    dsimp [tt]
    exact div_pos (mul_pos (by nlinarith only [hρ, mul_nonneg hδ.le hs.le])
      (by linarith)) hBpos
  have htlo : (1 - 2 * δ * s) * L ≤ ((t : ℝ) - (pools.D : ℝ)) * B := by
    have hf := Nat.lt_floor_add_one tt
    change tt < (t : ℝ) + 1 at hf
    apply le_of_lt
    have hf' := mul_lt_mul_of_pos_right hf hBpos
    have httB : tt * B = (1 - δ * s) * L := div_mul_cancel₀ _ hBpos.ne'
    rw [httB] at hf'
    linarith only [hf', hover']
  have htD : pools.D < t := by
    have h := (mul_pos hρ (by linarith : 0 < L)).trans_le htlo
    have h' := pos_of_mul_pos_left h hBpos.le
    exact_mod_cast sub_pos.mp h'
  have hthi : (t : ℝ) * B ≤ (1 - δ * s) * L :=
    (le_div_iff₀ hBpos).mp (Nat.floor_le htt.le)
  have htL : (t : ℝ) ≤ L := by
    have hs' := mul_nonneg (mul_nonneg hδ.le hs.le) (by linarith : 0 ≤ L)
    have hh := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) t)
    linarith only [hthi, hh, hs']
  have htS : t < pools.S.card := by
    have he := exp_lt_exp.mpr ((by linarith : (z : ℝ) + 1 < 2 * z).trans_le hR)
    exact_mod_cast htL.trans_lt (hLhi.trans_lt (he.trans_le pools.left_size))
  have hXcut : (pools.P : ℝ) * (exp B) ^ (t + pools.T.card) ≤ X := by
    have hp : 0 < (pools.P : ℝ) := by exact_mod_cast pools.prime.pos
    apply (le_of_le_of_eq · (exp_log hXpos))
    rw [← exp_log hp, ← exp_nat_mul, ← exp_add, exp_le_exp]
    rw [Nat.cast_add]
    have hT := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pools.right_length) hBpos.le
    have he := hBpos.le
    change _ ≤ L
    linarith only [hthi, hT, hover, he]
  have hbound := count_from_pools pools.prime pools.anchor_shift pools.dvd_modulus
    pools.anchor_separate_left pools.anchor_separate_right pools.disjoint pools.shifts
    pools.gcd_shifts pools.short_product pools.units pools.right_nonempty pools.right_product
    htD htS (exp B) (one_le_exp hBpos.le) (fun p hp => by
      rw [← exp_log (Nat.cast_pos.mpr (pools.shifts p hp).1.pos), exp_le_exp]
      exact pools.prime_size p hp) hXcut
  let N : ℝ := (counted a ν X).ncard
  have hN : 0 < N := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (t : ℝ) ^ t)
    exact (pow_pos (by exact_mod_cast (show 0 < pools.S.card by omega)) _).trans_le hbound
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hrpos : 0 < (pools.S.card : ℝ) := by exact_mod_cast (show 0 < pools.S.card by omega)
  have hcountlog := log_le_log (pow_pos hrpos (t - pools.D)) hbound
  change _ ≤ log ((t : ℝ) ^ t * N) at hcountlog
  rw [log_pow, log_mul (pow_ne_zero _ htpos.ne') hN.ne', log_pow, Nat.cast_sub htD.le] at hcountlog
  have hrlog : R ≤ log (pools.S.card : ℝ) := by
    have h := log_le_log (exp_pos _) pools.left_size
    rwa [log_exp] at h
  have hlogt : log (t : ℝ) ≤ (z : ℝ) + 1 := by
    have hh := log_le_log htpos (htL.trans hLhi)
    rwa [log_exp] at hh
  have hsB : (z : ℝ) + 1 ≤ δ * s * B := by
    have h := mul_le_mul_of_nonneg_left hBlo (mul_nonneg hδ.le hs.le)
    have heq : δ * s * ((z : ℝ) * v ^ 2) = (δ * v) * log v * z := by
      dsimp [s]; field_simp
    rw [heq] at h
    have hh := mul_le_mul hδv hv₂ (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hδ.le hvpos.le)
    nlinarith only [h, mul_le_mul_of_nonneg_right hh hzpos.le, hzR]
  have httloss : (t : ℝ) * log (t : ℝ) ≤ δ * s * L := calc
    _ ≤ (t : ℝ) * ((z : ℝ) + 1) := mul_le_mul_of_nonneg_left hlogt htpos.le
    _ ≤ (t : ℝ) * (δ * s * B) := mul_le_mul_of_nonneg_left hsB htpos.le
    _ ≤ _ := by
      have ht' : (t : ℝ) * B ≤ L := by
        nlinarith only [hthi, mul_nonneg (mul_nonneg hδ.le hs.le) (by linarith : 0 ≤ L)]
      nlinarith only [mul_le_mul_of_nonneg_left ht' (mul_nonneg hδ.le hs.le)]
  have hRat : (1 - (2 + 5 * δ) * s) * B ≤ R := by
    have hEq : B - R = (2 + 5 * δ) * s * ((z : ℝ) * v ^ 2) := by
      dsimp [B, R, s]; field_simp; ring
    nlinarith only [hEq, mul_le_mul_of_nonneg_left hBlo
      (mul_nonneg (show 0 ≤ 2 + 5 * δ by linarith) hs.le)]
  have hRatpos : 0 ≤ 1 - (2 + 5 * δ) * s := by
    nlinarith only [mul_le_mul (show 2 + 5 * δ ≤ 3 by linarith) hshi hs.le
      (by norm_num : (0 : ℝ) ≤ 3)]
  have hTnonneg : 0 ≤ (t : ℝ) - pools.D := sub_nonneg.mpr (by exact_mod_cast htD.le)
  have hRloss : (1 - (2 + 7 * δ) * s) * L ≤ ((t : ℝ) - (pools.D : ℝ)) *
      log (pools.S.card : ℝ) := calc
    _ ≤ (1 - (2 + 5 * δ) * s) * ((1 - 2 * δ * s) * L) := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg
        (show 0 ≤ 2 + 5 * δ by linarith) hs.le) (mul_nonneg (by linarith : 0 ≤ 2 * δ) hs.le))
        (by linarith : 0 ≤ L)
      linarith only [show (1 - (2 + 5 * δ) * s) * ((1 - 2 * δ * s) * L) -
        (1 - (2 + 7 * δ) * s) * L = (2 + 5 * δ) * s * (2 * δ * s) * L by ring, h]
    _ ≤ (1 - (2 + 5 * δ) * s) * (((t : ℝ) - (pools.D : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left htlo hRatpos
    _ ≤ ((t : ℝ) - (pools.D : ℝ)) * R := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hRat hTnonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left hrlog hTnonneg
  have hmain : (1 - (2 + 8 * δ) * s) * L ≤ log N := by
    linarith only [hcountlog, hRloss, httloss]
  let u := log (log L)
  have hu₁ : v ≤ u := log_le_log hzpos hLv
  have hup : u ≤ (1 + δ) * v := by
    have hdouble : log L ≤ 2 * (z : ℝ) := by linarith only [hLv', hzR]
    have hh := log_le_log (hzpos.trans_le hLv) hdouble
    rw [log_mul (by norm_num) hzpos.ne'] at hh
    dsimp only [u]
    linarith only [hh, hδv, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hupos : 0 < u := hvpos.trans_le hu₁
  have hratio : s ≤ (1 + δ) * (log u / u) := by
    rw [show (1 + δ) * (log u / u) = ((1 + δ) * log u) / u by ring, le_div_iff₀ hupos]
    have hh := mul_le_mul_of_nonneg_left hup hs.le
    have hEq : s * ((1 + δ) * v) = (1 + δ) * log v := by dsimp [s]; field_simp
    rw [hEq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (log_le_log hvpos hu₁) (by linarith))
  have hcoeff : (2 + 8 * δ) * (1 + δ) ≤ 2 + ε := by
    have hh := mul_le_mul_of_nonneg_right hδ₁ hδ.le
    nlinarith only [hh, hδe, hδ.le]
  have hlogun : 0 ≤ log u / u :=
    div_nonneg ((show 0 ≤ log v by linarith).trans (log_le_log hvpos hu₁)) hupos.le
  have hfinal : (2 + 8 * δ) * s ≤ (2 + ε) * (log u / u) :=
    (mul_le_mul_of_nonneg_left hratio (by linarith)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff hlogun)
  rw [rpow_def_of_pos hXpos]
  change exp (L * (1 - (2 + ε) * log u / u)) ≤ N
  rw [← exp_log hN, exp_le_exp]
  rw [mul_div_assoc]
  refine le_trans ?_ hmain
  rw [mul_comm (1 - (2 + 8 * δ) * s)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfinal 1) (by linarith)

private theorem counted_one_eight_subset_zero (X : ℝ) : counted 1 8 X ⊆ counted 0 1 X := by
  classical
  intro n hn
  obtain ⟨hnX, hnAA, hgc⟩ := hn
  let F := n.primeFactors
  have hF : F.Nonempty := by
    by_contra! he
    change F.gcd _ = (8 : ℤ) at hgc
    rw [he, gcd_empty] at hgc
    norm_num at hgc
  obtain ⟨p, hp⟩ := hF
  have hpp := Nat.prime_of_mem_primeFactors hp
  have htwo : ∃ q ∈ F, q ≠ p := by
    by_contra! h
    have hF' : F = {p} := by
      ext q
      rw [mem_singleton]
      exact ⟨h q, fun hq => hq ▸ hp⟩
    change F.gcd (fun p => (p : ℤ) - 1) = (8 : ℤ) at hgc
    rw [hF', gcd_singleton, Int.normalize_of_nonneg (by have := hpp.one_lt; omega :
      0 ≤ (p : ℤ) - 1)] at hgc
    have hp9 : p = 9 := by omega
    exact (by decide : ¬ Nat.Prime 9) (hp9 ▸ hpp)
  obtain ⟨q, hq, hpq⟩ := htwo
  have hqp := Nat.prime_of_mem_primeFactors hq
  refine ⟨hnX, ⟨hnAA.1, ?_⟩, ?_⟩
  · intro r hr
    simp only [sub_zero]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hr)
  · simp only [sub_zero]
    apply dvd_antisymm_of_normalize_eq Finset.normalize_gcd (by simp)
    · have hd := Int.dvd_coe_gcd (gcd_dvd (f := fun r : ℕ => (r : ℤ)) hp)
        (gcd_dvd (f := fun r : ℕ => (r : ℤ)) hq)
      simpa [Int.gcd_natCast_natCast, ((Nat.coprime_primes hpp hqp).mpr hpq.symm).gcd_eq_one]
        using hd
    · exact one_dvd _

@[expose] public section

/-- **Conditional lower bound for $(a, a)$-Carmichael numbers with prescribed gcd.** Assume
Conjecture 2: there are a real number $A \ge 2$ and a natural number $l_0$ such that for every
natural number $l \ge l_0$ and every integer $b$ with $\gcd(b, l) = 1$ there is a prime $p$ with
$p \equiv b \pmod{l}$ and $p < l (\log l)^A$. Let $a$ be an integer and $\nu$ a positive integer
with $\gcd(a, \nu) = 1$ and $a + \nu$ odd. For real $X$ let $C_\nu(X, a)$ be the number of
$(a, a)$-Carmichael numbers $n \le X$ for which the nonnegative greatest common divisor of the
integers $p - a$, over the primes $p$ dividing $n$, equals $\nu$. Then for every $\varepsilon > 0$
and all sufficiently large real $X$,
$$C_\nu(X, a) \ge X^{1 - (2 + \varepsilon) \log\log\log\log X / \log\log\log X}.$$

This is the paper's bound $C_\nu(X, a) \ge X^{1 - (2 + o(1)) \log\log\log\log X / \log\log\log X}$,
with $2 + \varepsilon$ in place of $2 + o(1)$.

Source: definitions of $C_\nu(X, a)$ and Conjecture 2 read from the arXiv version
(arXiv:2607.02738); the theorem's journal wording matches it.

Source: Thomas Wright, *(a,a)-Carmichael Numbers and Greatest Common Divisors of p-a*,
INTEGERS 26 (2026), Article A123, Theorem 1 (`integers-2026-A123-thm-1`). -/
public theorem aaCarmichael_count_ge_of_least_prime_in_progression_bound
    (hconj : ∃ A : ℝ, 2 ≤ A ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, Int.gcd b l = 1 →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD l] ∧ (p : ℝ) < l * Real.log l ^ A)
    (a : ℤ) (ν : ℕ) (hν : 0 < ν) (hcop : Int.gcd a ν = 1) (hpar : Odd (a + ν))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * Real.log (Real.log (Real.log (Real.log X))) /
          Real.log (Real.log (Real.log X))) ≤
        ({n : ℕ | (n : ℝ) ≤ X ∧ IsAACarmichael a n ∧
            n.primeFactors.gcd (fun p => (p : ℤ) - a) = ν}.ncard : ℝ)
    := by
  obtain ⟨A, hA, l₀, hbound⟩ := hconj
  by_cases ha : a = 0
  · subst a
    have hν' : ν = 1 := by simpa using hcop
    subst ν
    filter_upwards [asymptotic_count_nonzero hA hbound (by decide : (1 : ℤ) ≠ 0)
      (by decide : (0 : ℕ) < 8) (by decide) (by decide) hε] with X hX
    apply hX.trans
    change ((counted 1 8 X).ncard : ℝ) ≤ ((counted 0 1 X).ncard : ℝ)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (counted_one_eight_subset_zero X)
      (counted_finite 0 1 X))
  · exact asymptotic_count_nonzero hA hbound ha hν hcop hpar hε

end

end MetaMathlibExt
