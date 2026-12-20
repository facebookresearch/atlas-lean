/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.JacobiAgreementChineseRemainder
public import MathlibExt.NumberTheory.JacobiAgreementUnitsLift
public import MathlibExt.NumberTheory.JacobiKernelLift
public import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
public import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift
public import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
public import MathlibExt.NumberTheory.UnitSquareThreeSumset
public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreDavenportConstant
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiConsecutiveConstant
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfThreeCoprime
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstantTwoPrimes
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreWeightedZeroSum

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.NumberTheory.UnitWeightedZeroSumConstants

/-!
# Consecutive constant of the Jacobi–Legendre weights

`MetaMathlibExt.jacobi_eq_legendre_consecutive_constant` computes the least forcing length
for squarefree moduli with prime factors at least seven and with a number of prime factors
different from two. The upper bound comes from lifting along Chinese remainder coordinates
or cancelling the full sequence. The unit-weighted constant gives the lower bound.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 35
(`jis-2024-24.1.7-thm-35`).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `ℤ_n` has an
`A`-weighted zero-sum subsequence of consecutive terms; `C_A(n)` is its least element. -/
local notation "consecutiveSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0}

section Helpers

private lemma modulus_odd {n : ℕ} (h0 : n ≠ 0)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  apply Nat.coprime_two_left.mp
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro h
  have := h7 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, h0⟩)
  omega

private lemma coordinates_injective {n p : ℕ} (hsf : Squarefree n) (hd : p ∣ n) :
    Function.Injective ((ZMod.castHom hd (ZMod p)).prod
      (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / p)))) := by
  have hmul := Nat.mul_div_cancel' hd
  have hc : p.Coprime (n / p) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsf)
  let e := (ZMod.ringEquivCongr hmul.symm).trans (ZMod.chineseRemainder hc)
  have he : e.toRingHom = (ZMod.castHom hd (ZMod p)).prod
      (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / p))) := Subsingleton.elim _ _
  rw [← he]
  exact e.injective

private lemma interval_of_full {n k : ℕ} {A : Set (ZMod n)} {x : Fin k → ZMod n}
    (hk : 0 < k) (hx : HasWeightedZeroSum A x) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  obtain ⟨a, ha, hz⟩ := hx
  let s : Fin k := ⟨0, hk⟩
  let t : Fin k := ⟨k - 1, by omega⟩
  have hI : Finset.Icc s t = Finset.univ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_def, s, t]
    exact ⟨Nat.zero_le _, by have := i.isLt; omega⟩
  exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨s, t, Nat.zero_le _, a, fun i _ => ha i, hI.symm ▸ hz⟩

-- If every disjoint block meets the support, selecting a point from each block
-- gives at least as many support points as blocks.
open scoped Classical in
private lemma empty_block {k b l : ℕ} (hbl : b * l ≤ k) (P : Fin k → Prop)
    [DecidablePred P]
    (hcard : (Finset.univ.filter P).card < b) :
    ∃ d : ℕ, ∃ hd : d + l ≤ k, ∀ i : Fin l, ¬ P (Fin.castLE hd (i.natAdd d)) := by
  classical
  by_contra! h
  have hbound (j : Fin b) : j.val * l + l ≤ k := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right l j.isLt).trans hbl
  choose i hi using fun j : Fin b => h (j.val * l) (hbound j)
  let f (j : Fin b) : Fin k := Fin.castLE (hbound j) ((i j).natAdd (j.val * l))
  have hmono : StrictMono f := by
    intro a c hac
    change a.val * l + (i a).val < c.val * l + (i c).val
    calc
      _ < a.val * l + l := Nat.add_lt_add_left (i a).isLt _
      _ ≤ c.val * l := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right l hac
      _ ≤ _ := Nat.le_add_right _ _
  have hsub : Finset.univ.map ⟨f, hmono.injective⟩ ⊆ Finset.univ.filter P := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi a⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma interval_of_block {n k l d : ℕ} {A : Set (ZMod n)} (hd : d + l ≤ k)
    (x : Fin k → ZMod n)
    (h : HasConsecutiveWeightedZeroSumSubseq A (fun i : Fin l => x (Fin.castLE hd (i.natAdd d)))) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  let f : Fin l ↪ Fin k := (Fin.natAddEmb d).trans (Fin.castLEEmb hd)
  let w := Function.extend f a (fun _ => 0)
  have hw (i : Fin l) : w (f i) = a i := f.injective.extend_apply a _ i
  have hI : (Finset.Icc s t).map f = Finset.Icc (f s) (f t) := by
    simp only [f, ← Finset.map_map, Fin.map_natAddEmb_Icc, Fin.map_castLEEmb_Icc]
    rfl
  apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
  refine ⟨f s, f t, Nat.add_le_add_left hst d, w, ?_, ?_⟩
  · intro i hi
    rw [← hI] at hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (hw j).symm ▸ ha j hj
  · have hf (i : Fin l) : f i = Fin.castLE hd (i.natAdd d) := rfl
    rw [← hI, Finset.sum_map]
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro i _
    rw [hw, hf]

private lemma interval_of_zero_coordinate {n p m k : ℕ} {A : Set (ZMod n)} {B : Set (ZMod m)}
    (f : ZMod n →+* ZMod p) (g : ZMod n →+* ZMod m) (hinj : Function.Injective (f.prod g))
    (x : Fin k → ZMod n) (hx : ∀ i, f (x i) = 0) (hB : B ⊆ g '' A)
    (h : HasConsecutiveWeightedZeroSumSubseq B (fun i => g (x i))) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  classical
  obtain ⟨s, t, hst, b, hb, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  choose a ha heq using fun i : Finset.Icc s t => hB (hb i i.property)
  let w (i : Fin k) := if hi : i ∈ Finset.Icc s t then a ⟨i, hi⟩ else 0
  apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
  refine ⟨s, t, hst, w, ?_, hinj ?_⟩
  · intro i hi
    simpa only [w, dite_eq_left hi] using ha ⟨i, hi⟩
  · apply Prod.ext
    · change f (∑ i ∈ Finset.Icc s t, w i * x i) = f 0
      simp only [map_sum, map_mul, hx, mul_zero, Finset.sum_const_zero, map_zero]
    · change g (∑ i ∈ Finset.Icc s t, w i * x i) = g 0
      rw [map_sum, map_zero, ← hsum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_mul, w, dite_eq_left hi, heq ⟨i, hi⟩]

private lemma coprime_iff_cast_ne_zero {n p : ℕ} [NeZero n] (hp : p.Prime) (hd : p ∣ n)
    (x : ZMod n) :
    Nat.Coprime x.val p ↔ ZMod.castHom hd (ZMod p) x ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← isUnit_iff_ne_zero, ZMod.isUnit_iff_coprime]

-- Two units exhaust the support at every complementary prime with at most two
-- nonzero entries. Outside their positions, every complementary prime divides the term.
open scoped Classical in
private lemma complementary_support_le_two {n m k : ℕ} [NeZero n] (hd : m ∣ n)
    (hsf : Squarefree m) (x : Fin k → ZMod n)
    (hU : 1 < (Finset.univ.filter
      fun i => IsUnit (ZMod.castHom hd (ZMod m) (x i))).card)
    (hsmall : ∀ p ∈ m.primeFactors,
      (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card < 3) :
    (Finset.univ.filter fun i => ZMod.castHom hd (ZMod m) (x i) ≠ 0).card ≤ 2 := by
  classical
  let g := ZMod.castHom hd (ZMod m)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hU
  have huvcard : ({u, v} : Finset (Fin k)).card = 2 := Finset.card_pair huv
  have hunit (i : Fin k) (hi : IsUnit (g (x i))) : Nat.Coprime (x i).val m := by
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.isUnit_iff_coprime] at hi
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) :
      Finset.univ.filter (fun i => Nat.Coprime (x i).val p) = {u, v} := by
    let S := Finset.univ.filter fun i => Nat.Coprime (x i).val p
    have hsub : {u, v} ⊆ S := by
      intro i hi
      have hdi := Nat.dvd_of_mem_primeFactors hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hunit _ (Finset.mem_filter.mp hu).2).coprime_dvd_right hdi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hunit _ (Finset.mem_filter.mp hv).2).coprime_dvd_right hdi⟩
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [huvcard]
    exact Nat.le_of_lt_succ (hsmall p hp)
  have hsub : Finset.univ.filter (fun i => g (x i) ≠ 0) ⊆ {u, v} := by
    intro i hi
    by_contra hn
    have hdiv : m ∣ (x i).val := by
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      intro p hp
      apply Classical.not_not.mp
      intro h
      have hc := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr h
      have hmem : i ∈ Finset.univ.filter (fun j => Nat.Coprime (x j).val p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc.symm⟩
      exact hn (hsupp p hp ▸ hmem)
    have : NeZero m := ⟨hsf.ne_zero⟩
    apply (Finset.mem_filter.mp hi).2
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hdiv
  exact (Finset.card_le_card hsub).trans_eq huvcard

private lemma agreement_upper {n p' : ℕ} (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : Ω n ≠ 2) (hp' : p' ∈ n.primeFactors) :
    2 ^ Ω n ∈ weightedConsecutiveDefiningSet n (jacobiEqSet n p') := by
  classical
  have : NeZero n := ⟨hsf.ne_zero⟩
  have hn := modulus_odd hsf.ne_zero h7
  have hP' := Nat.prime_of_mem_primeFactors hp'
  have hd' := Nat.dvd_of_mem_primeFactors hp'
  have hunit := (unit_weighted_zero_sum_constants n hn.pos).2
  by_cases hprime : n.Prime
  · have hp'n : p' = n := (Nat.prime_dvd_prime_iff_eq hP' hprime).mp hd'
    subst p'
    have hset : jacobiEqSet n n = {z : ZMod n | IsUnit z} := by
      ext z
      simp [mem_jacobiEqSet_iff]
    rw [hset]
    simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff]
      using hunit.1
  have hΩpos : 0 < Ω n := (ArithmeticFunction.cardFactors_pos_iff_one_lt).mpr
    (hP'.one_lt.trans_le (Nat.le_of_dvd hn.pos hd'))
  have hΩone : Ω n ≠ 1 := fun h => hprime (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  have hΩthree : 3 ≤ Ω n := by omega
  have hlen : 8 ≤ (2 : ℕ) ^ Ω n := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hΩthree
  refine ⟨pow_pos (by decide) _, fun x => ?_⟩
  by_cases htwo : ∀ p ∈ n.primeFactors,
    2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card
  · let m := n / p'
    have hm := Nat.div_dvd_of_dvd hd'
    let f := ZMod.castHom hd' (ZMod p')
    let g := ZMod.castHom hm (ZMod m)
    by_cases hcase : (Finset.univ.filter fun i => IsUnit (g (x i))).card ≤ 1 ∨
        ∃ p ∈ m.primeFactors, 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card
    · exact interval_of_full (pow_pos (by decide) _)
        (jacobi_eq_legendre_weighted_zero_sum n p' _ hsf h7 hp' x htwo hcase)
    · push Not at hcase
      have hmsf := hsf.squarefree_of_dvd hm
      have hcard : (Finset.univ.filter (fun i => g (x i) ≠ 0)).card ≤ 2 :=
        complementary_support_le_two hm hmsf x hcase.1 hcase.2
      obtain ⟨d, hd, hz⟩ := empty_block (b := 3) (l := 2) (by omega)
        (fun i => g (x i) ≠ 0) (by omega)
      apply interval_of_block hd x
      have hcop : p'.Coprime m := Nat.coprime_of_squarefree_mul
        ((Nat.mul_div_cancel' hd').symm ▸ hsf)
      have hinj : Function.Injective (g.prod f) := by
        intro a b hab
        apply coordinates_injective hsf hd'
        exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
      apply interval_of_zero_coordinate (B := {z : ZMod p' | IsUnit z}) g f hinj _
        (fun i => not_ne_iff.mp (hz i))
      · intro z hz
        exact units_prime_subset_image_jacobi_eq_legendre n p' hn hP' hd' hcop z hz
      · apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
        have hprimeUnit := (unit_weighted_zero_sum_constants p' hP'.pos).2.1.2
        rw [ArithmeticFunction.cardFactors_apply_prime hP', pow_one] at hprimeUnit
        exact hprimeUnit _
  · push Not at htwo
    obtain ⟨p, hp, hsmall⟩ := htwo
    have hP := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    let m := n / p
    have hm : m ∣ n := Nat.div_dvd_of_dvd hd
    have hmsf := hsf.squarefree_of_dvd hm
    have hmo := hn.of_dvd_nat hm
    have hmul := Nat.mul_div_cancel' hd
    have hcop : p.Coprime m := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsf)
    have hΩm : Ω m + 1 = Ω n := by
      have h := ArithmeticFunction.cardFactors_mul hP.ne_zero hmsf.ne_zero
      rw [hmul, ArithmeticFunction.cardFactors_apply_prime hP] at h
      omega
    have hnotprime : ¬ m.Prime := by
      intro h
      have := ArithmeticFunction.cardFactors_apply_prime h
      omega
    have hm7 (q : ℕ) (hq : q ∈ m.primeFactors) : 7 ≤ q :=
      h7 q (Nat.primeFactors_mono hm hsf.ne_zero hq)
    have hblock : 2 * (2 : ℕ) ^ Ω m ≤ (2 : ℕ) ^ Ω n := by
      rw [← hΩm, pow_succ, Nat.mul_comm]
    let f := ZMod.castHom hd (ZMod p)
    let g := ZMod.castHom hm (ZMod m)
    have hcard : (Finset.univ.filter (fun i => f (x i) ≠ 0)).card < 2 := by
      simpa only [f, ← coprime_iff_cast_ne_zero hP hd] using hsmall
    obtain ⟨d, hdblock, hz⟩ := empty_block hblock (fun i => f (x i) ≠ 0) hcard
    apply interval_of_block hdblock x
    apply interval_of_zero_coordinate f g (coordinates_injective hsf hd) _
      (fun i => not_ne_iff.mp (hz i))
    · intro z hz
      exact jacobi_kernel_subset_image_jacobi_eq_legendre n p p' hn hP hP' hd hd' hcop z hz
    · apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      exact ((jacobi_consecutive_constant m hmo hmsf).2 hnotprime hm7).1.2 _

end Helpers

/-- **Consecutive constant of the Jacobi–Legendre weights.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $C_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a block of
consecutive terms $x_s, \dots, x_t$ with $s \le t$ and weights $a_s, \dots, a_t \in A$ such that
$a_s x_s + \dots + a_t x_t = 0$. Let $n$ be a squarefree natural number all of whose prime
divisors are at least $7$, with $\Omega(n) \ne 2$, where $\Omega(n)$ is the number of prime factors
of $n$ counted with multiplicity. Let $p'$ be a prime divisor of $n$ and let $L(n;p')$ be the
set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$ whose Jacobi symbol $\left(\frac{x}{n}\right)$ equals
the Legendre symbol $\left(\frac{x}{p'}\right)$. Then $C_{L(n;p')}(n) = 2^{\Omega(n)}$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 35
(`jis-2024-24.1.7-thm-35`). -/
public theorem jacobi_eq_legendre_consecutive_constant (n p' : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : Ω n ≠ 2) (hp' : p' ∈ n.primeFactors) :
    IsLeast (consecutiveSet n (jacobiEqSet n p')) (2 ^ Ω n)
    := by
  refine ⟨?_, ?_⟩
  · simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff] using
      agreement_upper hsf h7 hΩ hp'
  · intro k hk
    apply (unit_weighted_zero_sum_constants n (Nat.pos_of_ne_zero hsf.ne_zero)).2.2
    refine ⟨hk.1, fun x => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hk.2 x
    exact ⟨s, t, hst, a, fun i hi => (mem_jacobiEqSet_iff.mp (ha i hi)).1, hsum⟩

end

end MetaMathlibExt
