/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import MathlibExt.NumberTheory.FunctionField.BFreeConvolution
public import MathlibExt.NumberTheory.FunctionField.KappaPowMoebius
public import MathlibExt.NumberTheory.FunctionField.MonicConvolution
public import MathlibExt.NumberTheory.FunctionField.MonicCount
public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The cumulative two-fold divisor sum over B-free polynomials

`bFreeDivisorSum_two_isBigO` gives the two-fold divisor sum with its Euler product,
the correction to its linear factor, and an exponential error bound.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {F : Type*} [Field F]

private abbrev MonicPrime (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

private abbrev MonicPoly (F : Type*) [Field F] := {f : F[X] // f.Monic}

private abbrev MonicPair (F : Type*) [Field F] := MonicPoly F × MonicPoly F

private def pairDegree (v : MonicPair F) : ℕ := v.1.val.natDegree + v.2.val.natDegree

private def pairFree (κ : F[X] → ℕ) (S : Finset (MonicPrime F)) (v : MonicPair F) : Prop :=
  ∀ P ∈ S, ¬ P.val ^ κ P ∣ v.1.val * v.2.val

private theorem finite_degreeLE [Finite F] (N : ℕ) :
    {f : F[X] | f.natDegree ≤ N}.Finite := by
  let : Finite (degreeLT F (N + 1)) :=
    Finite.of_injective _ (degreeLTEquiv F (N + 1)).injective
  refine ((degreeLT F (N + 1) : Set F[X]).toFinite).subset ?_
  intro f hf
  exact mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf))

private theorem finite_pairs [Finite F] (n : ℤ) :
    {v : MonicPair F | (pairDegree v : ℤ) ≤ n}.Finite := by
  have h (v : MonicPoly F) (hv : v.val.natDegree ≤ n.toNat) :
      v.val ∈ {f : F[X] | f.natDegree ≤ n.toNat} := hv
  let A : Set (MonicPoly F) := Subtype.val ⁻¹' {f : F[X] | f.natDegree ≤ n.toNat}
  have hA : A.Finite := (finite_degreeLE n.toNat).preimage Subtype.val_injective.injOn
  refine (hA.prod hA).subset ?_
  intro v hv
  change (pairDegree v : ℤ) ≤ n at hv
  unfold pairDegree at hv
  constructor
  · exact h _ (by omega)
  · exact h _ (by omega)

private noncomputable def pairCount (κ : F[X] → ℕ) (S : Finset (MonicPrime F))
    (n : ℤ) : ℝ :=
  Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧ pairFree κ S v}

open Classical in
private theorem card_pairs_eq_sum [Finite F] (n : ℤ) (A : MonicPair F → Prop) :
    (Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧ A v} : ℝ) =
      ∑ v ∈ (finite_pairs (F := F) n).toFinset, (if A v then 1 else 0 : ℝ) := by
  classical
  have h : {v : MonicPair F | (pairDegree v : ℤ) ≤ n ∧ A v}.Finite :=
    (finite_pairs n).subset fun _ hv => hv.1
  have hf : h.toFinset = (finite_pairs (F := F) n).toFinset.filter A := by
    ext v
    simp
  have hc : Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧ A v} =
      h.toFinset.card := Nat.card_eq_card_finite_toFinset h
  rw [hc, hf, ← Finset.sum_filter, Finset.sum_const]
  simp

private theorem prime_degree_pos (P : MonicPrime F) : 0 < P.val.natDegree :=
  P.property.2.natDegree_pos

open Classical in
private theorem pow_dvd_iff_count (P : MonicPrime F) {f : F[X]} (hf : f ≠ 0) (k : ℕ) :
    P.val ^ k ∣ f ↔ k ≤ (normalizedFactors f).count P.val := by
  classical
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors P.property.2 hf,
    P.property.1.normalize_eq_self]
  norm_cast

private theorem pair_shift (κ : F[X] → ℕ) (S : Finset (MonicPrime F))
    (P : MonicPrime F) (hP : P ∉ S) (n : ℤ) (i j : ℕ) :
    (Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧
      (pairFree κ S v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val)} : ℝ) =
      pairCount κ S (n - ((i + j) * P.val.natDegree : ℕ)) := by
  let a := P.val ^ i
  let b := P.val ^ j
  have ha : a.Monic := P.property.1.pow _
  have hb : b.Monic := P.property.1.pow _
  let shift (v : MonicPair F) : MonicPair F :=
    (⟨a * v.1.val, ha.mul v.1.property⟩, ⟨b * v.2.val, hb.mul v.2.property⟩)
  have hdeg (v : MonicPair F) : pairDegree (shift v) =
      (i + j) * P.val.natDegree + pairDegree v := by
    simp only [shift, pairDegree, natDegree_mul ha.ne_zero v.1.property.ne_zero,
      natDegree_mul hb.ne_zero v.2.property.ne_zero, a, b, natDegree_pow, add_mul]
    ring
  have hfree (v : MonicPair F) : pairFree κ S (shift v) ↔ pairFree κ S v := by
    unfold pairFree
    apply forall_congr'
    intro Q
    apply imp_congr_right
    intro hQ
    have hne : P.val ≠ Q.val := fun h => hP (Subtype.ext h ▸ hQ)
    have hnot : ¬ Q.val ∣ P.val := by
      intro hd
      exact hne (eq_of_monic_of_associated P.property.1 Q.property.1
        (associated_of_dvd_dvd (Q.property.2.dvd_symm P.property.2 hd) hd))
    have hnd : ¬ Q.val ∣ a * b := by
      intro hd
      rcases Q.property.2.prime.dvd_mul.mp hd with h | h
      · exact hnot (Q.property.2.prime.dvd_of_dvd_pow h)
      · exact hnot (Q.property.2.prime.dvd_of_dvd_pow h)
    change (¬ Q.val ^ κ Q ∣ (a * v.1.val) * (b * v.2.val)) ↔ _
    rw [show (a * v.1.val) * (b * v.2.val) = (a * b) * (v.1.val * v.2.val) by ring]
    classical
    have hzero : (normalizedFactors (a * b)).count Q.val = 0 := by
      have hh := (pow_dvd_iff_count Q (mul_ne_zero ha.ne_zero hb.ne_zero) 1).not.mp
        (by simpa using hnd)
      omega
    rw [pow_dvd_iff_count Q (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero)
      (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero)), normalizedFactors_mul
      (mul_ne_zero ha.ne_zero hb.ne_zero) (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero),
      Multiset.count_add, hzero, zero_add, ← pow_dvd_iff_count Q
        (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero)]
  have hquot {c f : F[X]} (hc : c.Monic) (hf : f.Monic) (h : c ∣ f) :
      (f /ₘ c).Monic ∧ c * (f /ₘ c) = f := by
    obtain ⟨g, rfl⟩ := h
    rw [mul_divByMonic_cancel_left _ hc]
    exact ⟨hc.of_mul_monic_left hf, rfl⟩
  apply congrArg Nat.cast
  apply (Nat.card_congr ?_).symm
  refine
    { toFun := fun ⟨v, hv, hf⟩ => ⟨shift v, ?_, (hfree v).mpr hf, dvd_mul_right _ _,
        dvd_mul_right _ _⟩
      invFun := fun ⟨v, hv, hf, hv₁, hv₂⟩ =>
        let w : MonicPair F := (⟨_, (hquot ha v.1.property hv₁).1⟩,
          ⟨_, (hquot hb v.2.property hv₂).1⟩)
        have hw : shift w = v := Prod.ext
          (Subtype.ext (hquot ha v.1.property hv₁).2) (Subtype.ext (hquot hb v.2.property hv₂).2)
        ⟨w, by
          rw [← hw, hdeg, Nat.cast_add] at hv
          omega, (hfree w).mp (hw ▸ hf)⟩
      left_inv := fun v => Subtype.ext (Prod.ext
        (Subtype.ext (mul_divByMonic_cancel_left _ ha))
        (Subtype.ext (mul_divByMonic_cancel_left _ hb)))
      right_inv := fun v => Subtype.ext (Prod.ext
        (Subtype.ext (hquot ha v.val.1.property v.property.2.2.1).2)
        (Subtype.ext (hquot hb v.val.2.property v.property.2.2.2).2)) }
  rw [hdeg, Nat.cast_add]
  omega

-- Consecutive divisibility conditions isolate each possible valuation of the first factor.
private theorem bad_pair_indicator (k a b : ℕ) :
    (if k ≤ a + b then 1 else 0 : ℝ) =
      (∑ i ∈ Finset.range (k + 1), (if i ≤ a ∧ k - i ≤ b then 1 else 0 : ℝ)) -
      ∑ i ∈ Finset.range k, (if i + 1 ≤ a ∧ k - i ≤ b then 1 else 0 : ℝ) := by
  rw [Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have h (i : ℕ) :
      (if i ≤ a ∧ k - i ≤ b then 1 else 0 : ℝ) -
        (if i + 1 ≤ a ∧ k - i ≤ b then 1 else 0 : ℝ) =
        if i = a ∧ k - a ≤ b then 1 else 0 := by
    by_cases hi : i = a
    · subst i
      simp
    · by_cases hia : i ≤ a
      · simp [hi, hia, show i + 1 ≤ a by omega]
      · simp [hi, hia, show ¬ i + 1 ≤ a by omega]
  simp_rw [h]
  by_cases ha : a < k
  · rw [Finset.sum_eq_single a]
    · by_cases hab : k ≤ a + b <;>
        simp [hab, show ¬k ≤ a by omega, show (k - a ≤ b) ↔ k ≤ a + b by omega]
    · intro i _ hi
      simp [hi]
    · simp [ha]
  · have hz : ∑ i ∈ Finset.range k, (if i = a ∧ k - a ≤ b then 1 else 0 : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [show i ≠ a by simp at hi; omega]
    rw [hz]
    simp [show k ≤ a by omega, show k ≤ a + b by omega]

open Classical in
private theorem pairCount_insert [Finite F] (κ : F[X] → ℕ) (S : Finset (MonicPrime F))
    (P : MonicPrime F) (hP : P ∉ S) (n : ℤ) :
    pairCount κ (insert P S) n =
      pairCount κ S n -
        (κ P + 1 : ℝ) * pairCount κ S (n - (κ P * P.val.natDegree : ℕ)) +
        (κ P : ℝ) * pairCount κ S (n - ((κ P + 1) * P.val.natDegree : ℕ)) := by
  classical
  let k := κ P
  let d := P.val.natDegree
  let U := (finite_pairs (F := F) n).toFinset
  let A := pairFree κ S
  let B (v : MonicPair F) := P.val ^ k ∣ v.1.val * v.2.val
  let W (i j : ℕ) (v : MonicPair F) : ℝ :=
    if A v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val then 1 else 0
  have hW (i j : ℕ) : ∑ v ∈ U, W i j v = pairCount κ S (n - ((i + j) * d : ℕ)) := by
    let D (v : MonicPair F) := pairFree κ S v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val
    calc
      _ = ∑ v ∈ (finite_pairs (F := F) n).toFinset,
          @ite ℝ (D v) (Classical.propDecidable (D v)) 1 0 := by
        apply Finset.sum_congr rfl
        intro v _
        change (if D v then 1 else 0 : ℝ) = _
        by_cases hv : D v <;> simp [hv]
      _ = _ := (card_pairs_eq_sum n D).symm.trans (pair_shift κ S P hP n i j)
  have hsum (v : MonicPair F) :
      (if pairFree κ (insert P S) v then 1 else 0 : ℝ) =
        (if A v then 1 else 0 : ℝ) -
          ∑ i ∈ Finset.range (k + 1), W i (k - i) v +
          ∑ i ∈ Finset.range k, W (i + 1) (k - i) v := by
    have hi : pairFree κ (insert P S) v ↔ ¬B v ∧ A v := by simp [pairFree, A, B, k]
    have hb : B v ↔ k ≤ (normalizedFactors v.1.val).count P.val +
        (normalizedFactors v.2.val).count P.val := by
      dsimp only [B]
      rw [pow_dvd_iff_count P (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero),
        normalizedFactors_mul v.1.property.ne_zero v.2.property.ne_zero, Multiset.count_add]
    by_cases hv : A v
    · simp only [hi, hv, and_true, W, true_and, hb, pow_dvd_iff_count P v.1.property.ne_zero,
        pow_dvd_iff_count P v.2.property.ne_zero, ite_true]
      rw [show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring,
        ← bad_pair_indicator]
      split <;> simp_all
    · simp [hi, hv, W]
  unfold pairCount
  rw [card_pairs_eq_sum n, card_pairs_eq_sum n]
  change (∑ v ∈ U, _) = _
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
    Finset.sum_comm (s := U), ← pairCount]
  simp_rw [hW]
  have h₁ : (∑ i ∈ Finset.range (k + 1), pairCount κ S (n - ((i + (k - i)) * d : ℕ))) =
      (k + 1 : ℝ) * pairCount κ S (n - (k * d : ℕ)) := by
    calc
      _ = ∑ _i ∈ Finset.range (k + 1), pairCount κ S (n - (k * d : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show i + (k - i) = k by simp at hi; omega]
      _ = _ := by simp
  have h₂ : (∑ i ∈ Finset.range k, pairCount κ S (n - ((i + 1 + (k - i)) * d : ℕ))) =
      (k : ℝ) * pairCount κ S (n - ((k + 1) * d : ℕ)) := by
    calc
      _ = ∑ _i ∈ Finset.range k, pairCount κ S (n - ((k + 1) * d : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show i + 1 + (k - i) = k + 1 by simp at hi; omega]
      _ = _ := by simp
  rw [h₁, h₂]
  rfl

-- A prime of degree greater than the cutoff cannot exclude any of the counted pairs.
private theorem pairCount_eventually [Finite F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ) :
    ∀ᶠ S : Finset (MonicPrime F) in atTop, pairCount κ S N = bFreeDivisorSum κ 2 N := by
  classical
  let B : Set (F[X]) := {f | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}
  have hB : B.Finite := (finite_degreeLE N).subset fun _ hf => hf.2.1
  have hS₀ : {P : MonicPrime F | P.val.natDegree ≤ N}.Finite :=
    (finite_degreeLE (F := F) N).preimage Subtype.val_injective.injOn
  let S₀ := hS₀.toFinset
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have hfree (v : MonicPair F) (hv : pairDegree v ≤ N) :
      pairFree κ S v ↔ IsBFree κ (v.1.val * v.2.val) := by
    refine ⟨fun h p hp hirr hd => ?_, fun h p _ => h p p.property.1 p.property.2⟩
    let P : MonicPrime F := ⟨p, hp, hirr⟩
    apply h P (hS ?_) hd
    apply hS₀.mem_toFinset.mpr
    change p.natDegree ≤ N
    have hdeg := natDegree_le_of_dvd hd (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero)
    rw [natDegree_pow, natDegree_mul v.1.property.ne_zero v.2.property.ne_zero] at hdeg
    exact (Nat.le_mul_of_pos_left _ (by have := hκ p hp hirr; omega)).trans (hdeg.trans hv)
  let V (f : B) := {v : Fin 2 → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f.val}
  let e : {v : MonicPair F // (pairDegree v : ℤ) ≤ N ∧ pairFree κ S v} ≃ Σ f : B, V f :=
    { toFun := fun ⟨v, hv, hs⟩ =>
        have hd : (v.1.val * v.2.val).natDegree ≤ N := by
          rw [natDegree_mul v.1.property.ne_zero v.2.property.ne_zero]
          exact_mod_cast hv
        ⟨⟨_, v.1.property.mul v.2.property, hd, (hfree v (by exact_mod_cast hv)).mp hs⟩,
          ⟨![v.1.val, v.2.val], by intro i; fin_cases i <;> simp [v.1.property, v.2.property],
            by simp [Fin.prod_univ_two]⟩⟩
      invFun := fun ⟨f, v⟩ =>
        have he : v.val 0 * v.val 1 = f.val := by
          simpa [Fin.prod_univ_two] using v.property.2
        let w : MonicPair F := (⟨_, v.property.1 0⟩, ⟨_, v.property.1 1⟩)
        have hd : pairDegree w ≤ N := by
          simpa [pairDegree, w, natDegree_mul (v.property.1 0).ne_zero
            (v.property.1 1).ne_zero, ← he] using f.property.2.1
        ⟨w, by exact_mod_cast hd, (hfree w hd).mpr (he ▸ f.property.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨f, hf⟩, ⟨v, hv, hprod⟩⟩
        have he : v 0 * v 1 = f := by simpa [Fin.prod_univ_two] using hprod
        subst f
        have hvect : ![v 0, v 1] = v := by
          funext i
          fin_cases i <;> rfl
        dsimp only
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hvect)) }
  have : Finite B := hB
  have hfin : {v : MonicPair F | (pairDegree v : ℤ) ≤ N ∧ pairFree κ S v}.Finite :=
    (finite_pairs (F := F) (N : ℤ)).subset fun _ hv => hv.1
  have : Finite {v : MonicPair F // (pairDegree v : ℤ) ≤ N ∧ pairFree κ S v} := hfin
  have (f : B) : Finite (V f) :=
    Finite.of_injective (fun v => e.symm ⟨f, v⟩) (fun _ _ h => by
      have hh := e.symm.injective h
      simpa using hh)
  let := hB.fintype
  rw [pairCount, Nat.card_congr e, Nat.card_sigma, bFreeDivisorSum,
    finsum_mem_eq_finite_toFinset_sum _ hB]
  congr 1
  exact (Finset.sum_subtype _ (fun _ => hB.mem_toFinset) (monicDivisorCount 2)).symm

private noncomputable def mcount (q : ℝ) (n : ℤ) : ℝ :=
  q ^ n / (1 - 1 / q) * ((n : ℝ) + 1 - 1 / (q - 1))

private theorem count_empty_nat [Fintype F] (κ : F[X] → ℕ) (N : ℕ) :
    pairCount κ ∅ N = ∑ m ∈ Finset.range (N + 1), (m + 1 : ℝ) * (Fintype.card F : ℝ) ^ m := by
  classical
  let G (m : ℕ) := {f : F[X] // f.Monic ∧ f.natDegree = m}
  let E (m : ℕ) : G m ≃ (Fin m → F) :=
    (monicEquivDegreeLT m).trans (degreeLTEquiv F m).toEquiv
  let (m : ℕ) : Fintype (G m) := Fintype.ofEquiv _ (E m).symm
  let e : {v : MonicPair F // (pairDegree v : ℤ) ≤ (N : ℤ) ∧ pairFree κ ∅ v} ≃
      Σ m : Fin (N + 1), Σ i : Fin (m.val + 1), G i × G (m.val - i.val) :=
    { toFun := fun ⟨v, hv, _⟩ =>
        ⟨⟨pairDegree v, by omega⟩, ⟨v.1.val.natDegree, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩,
          ⟨v.1.val, v.1.property, rfl⟩,
          ⟨v.2.val, v.2.property, by simp [pairDegree]⟩⟩
      invFun := fun ⟨m, i, a, b⟩ =>
        ⟨(⟨a, a.property.1⟩, ⟨b, b.property.1⟩), by
          simp only [pairDegree, a.property.2, b.property.2]
          have := m.isLt
          have := i.isLt
          omega, by simp [pairFree]⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨m, hm⟩, ⟨i, hi⟩, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
        change a.natDegree = i at ha'
        change b.natDegree = m - i at hb'
        change i < m + 1 at hi
        subst i
        have he : m = a.natDegree + b.natDegree := by omega
        subst m
        rfl }
  have hcard (m : ℕ) : Fintype.card (G m) = Fintype.card F ^ m := by
    rw [Fintype.card_congr (E m), Fintype.card_fun, Fintype.card_fin]
  rw [pairCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ = ∑ _i : Fin (m.val + 1), (Fintype.card F : ℝ) ^ m.val := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fintype.card_prod, hcard, Nat.cast_pow, ← pow_add]
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    _ = _ := by simp

private theorem sum_linear_geom {q : ℝ} (hq : 1 < q) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (m + 1 : ℝ) * q ^ m) =
      mcount q N + 1 / (q - 1) ^ 2 := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hden : 1 - 1 / q = (q - 1) / q := by field_simp
  induction N with
  | zero =>
    simp [mcount]
    field_simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = mcount q ((N + 1 : ℕ) : ℤ) + _
    have hn : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by norm_cast
    simp only [mcount, hn, hden, zpow_add₀ hq0, zpow_one, zpow_natCast, Int.cast_add,
      Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring

private theorem poly_geom_bound {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * r ^ n ≤ C := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
  have hs₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have hs₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hs₀ := summable_geometric_of_lt_one hr hr₁
  have hs : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n := by
    convert (hs₂.add (hs₁.mul_left 2)).add hs₀ using 1
    ext n
    simp only [pow_one]
    ring
  have hnon (n : ℕ) : 0 ≤ ((n : ℝ) + 1) ^ 2 * r ^ n := by positivity
  exact ⟨_, tsum_nonneg hnon, fun n => hs.le_tsum n fun j _ => hnon j⟩

-- The negative cutoffs are needed because adding a prime shifts the argument of the count.
private theorem empty_error [Fintype F] (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s)
    (hs₁ : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ,
      |pairCount κ ∅ n - mcount (Fintype.card F) n| ≤ C * (Fintype.card F : ℝ) ^ (s * n) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  have hden : 0 < 1 - 1 / q := by
    have := (div_lt_one hq₀).mpr hq
    linarith
  let r := q ^ (s - 1)
  obtain ⟨D, hD, hgeom⟩ := poly_geom_bound (r := r) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  let C := 1 / (q - 1) ^ 2 + D * (1 + 1 / (q - 1)) / (1 - 1 / q)
  have hC₀ : 1 / (q - 1) ^ 2 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₁ : D * (1 + 1 / (q - 1)) / (1 - 1 / q) ≤ C :=
    le_add_of_nonneg_left (by positivity)
  have hC : 0 ≤ C := le_trans (by positivity) hC₀
  refine ⟨C, hC, ?_⟩
  intro n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    change |pairCount κ ∅ n - mcount q n| ≤ C * q ^ (s * ((n : ℤ) : ℝ))
    rw [count_empty_nat, sum_linear_geom hq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact hC₀.trans (le_mul_of_one_le_right hC
      (Real.one_le_rpow hq.le (by positivity)))
  · have hz : pairCount κ ∅ n = 0 := by
      have : IsEmpty {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧ pairFree κ ∅ v} :=
        ⟨fun v => by have := v.property.1; omega⟩
      simp [pairCount]
    let m := (-n).toNat
    have hm : n = -(m : ℤ) := by omega
    change |pairCount κ ∅ n - mcount q n| ≤ C * q ^ (s * (n : ℝ))
    rw [hz, zero_sub, abs_neg, mcount, abs_mul, abs_of_pos (div_pos (zpow_pos hq₀ _) hden)]
    have hh : |(n : ℝ) + 1 - 1 / (q - 1)| ≤
        (1 + 1 / (q - 1)) * ((m : ℝ) + 1) ^ 2 := by
      rw [hm, Int.cast_neg, Int.cast_natCast]
      have hm₀ : 0 ≤ (m : ℝ) := by positivity
      have hd : 0 ≤ 1 / (q - 1) := by positivity
      apply abs_le.mpr
      constructor <;>
        nlinarith [sq_nonneg (m : ℝ), mul_nonneg hd (sq_nonneg (m : ℝ)),
          mul_nonneg hd hm₀]
    have he : q ^ n = q ^ (s * (n : ℝ)) * r ^ m := by
      rw [← Real.rpow_intCast, hm, Int.cast_neg, Int.cast_natCast, show r = q ^ (s - 1) from rfl,
        ← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_add hq₀]
      congr 1
      ring
    calc
      _ ≤ q ^ n / (1 - 1 / q) * ((1 + 1 / (q - 1)) * ((m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ( ((m : ℝ) + 1) ^ 2 * r ^ m) * (1 + 1 / (q - 1)) /
          (1 - 1 / q) * q ^ (s * (n : ℝ)) := by rw [he]; ring
      _ ≤ _ := by
        gcongr
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hgeom m) (by positivity)) hden.le).trans hC₁

private def shiftDegree (k d : ℕ) : ℕ := k * d

private noncomputable def factor (q : ℝ) (k d : ℕ) : ℝ :=
  1 - (k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ)) +
    (k : ℝ) * q ^ (-(shiftDegree (k + 1) d : ℤ))

private noncomputable def moment (q : ℝ) (k d : ℕ) : ℝ :=
  ((k + 1 : ℝ) * shiftDegree k d * q ^ (-(shiftDegree k d : ℤ)) -
    (k : ℝ) * shiftDegree (k + 1) d * q ^ (-(shiftDegree (k + 1) d : ℤ))) / factor q k d

private noncomputable def majorant (q s : ℝ) (k d : ℕ) : ℝ :=
  (k + 1 : ℝ) * q ^ (-s * (shiftDegree k d : ℝ)) +
    (k : ℝ) * q ^ (-s * (shiftDegree (k + 1) d : ℝ))

private theorem factor_geom (x : ℝ) (k : ℕ) :
    1 - (k + 1 : ℝ) * x ^ k + (k : ℝ) * x ^ (k + 1) =
      (1 - x) ^ 2 * ∑ j ∈ Finset.range k, (j + 1 : ℝ) * x ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Nat.cast_succ, pow_succ x (k + 1), pow_succ x k]
    ring

private theorem zpow_shiftDegree (q : ℝ) (k d : ℕ) :
    q ^ (-(shiftDegree k d : ℤ)) = (q ^ (-(d : ℤ))) ^ k := by
  rw [← zpow_natCast, ← zpow_mul, shiftDegree, Nat.cast_mul]
  congr 1
  ring

/-- **Lower bound for a polynomial Euler factor.** For $q\ge 2$ and positive integers $k,d$,
$1-(k+1)q^{-kd}+kq^{-(k+1)d}\ge 1/4$. -/
public theorem one_div_four_le_bFreeEulerFactor {q : ℝ} (hq : 2 ≤ q) {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    1 / 4 ≤ 1 - (k + 1 : ℝ) * q ^ (-(↑(k * d) : ℤ)) +
      (k : ℝ) * q ^ (-(↑((k + 1) * d) : ℤ)) := by
  change 1 / 4 ≤ factor q k d
  let x := q ^ (-(d : ℤ))
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hx₀ : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := by
    rw [show x = q ^ (-(d : ℤ)) from rfl, zpow_neg, zpow_natCast, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact hq.trans (by simpa using pow_le_pow_right₀ hq₁ (show 1 ≤ d by omega))
  rw [factor, zpow_shiftDegree, zpow_shiftDegree, factor_geom]
  have hsum : 1 ≤ ∑ j ∈ Finset.range k, (j + 1 : ℝ) * x ^ j := by
    simpa using Finset.single_le_sum
      (f := fun j : ℕ => (j + 1 : ℝ) * x ^ j) (fun _ _ => by positivity)
      (Finset.mem_range.mpr hk)
  exact (show 1 / 4 ≤ (1 - x) ^ 2 by nlinarith).trans
    (le_mul_of_one_le_right (sq_nonneg _) hsum)

private theorem majorant_nonneg {q s : ℝ} (hq : 0 < q) (k d : ℕ) :
    0 ≤ majorant q s k d := by unfold majorant; positivity

private noncomputable def mainTerm (q : ℝ) (κ : F[X] → ℕ) (S : Finset (MonicPrime F))
    (n : ℤ) : ℝ :=
  q ^ n / (1 - 1 / q) * (∏ P ∈ S, factor q (κ P) P.val.natDegree) *
    ((n : ℝ) + 1 - 1 / (q - 1) + ∑ P ∈ S, moment q (κ P) P.val.natDegree)

open Classical in
private theorem mainTerm_insert {q : ℝ} (hq : 2 ≤ q) (κ : F[X] → ℕ)
    (S : Finset (MonicPrime F)) (P : MonicPrime F) (hP : P ∉ S) (hk : 0 < κ P) (n : ℤ) :
    mainTerm q κ (insert P S) n =
      mainTerm q κ S n -
        (κ P + 1 : ℝ) * mainTerm q κ S (n - (κ P * P.val.natDegree : ℕ)) +
        (κ P : ℝ) * mainTerm q κ S (n - ((κ P + 1) * P.val.natDegree : ℕ)) := by
  have hq₀ : q ≠ 0 := by linarith
  have hf : factor q (κ P) P.val.natDegree ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (one_div_four_le_bFreeEulerFactor hq hk (prime_degree_pos P)))
  simp only [mainTerm, Finset.prod_insert hP, Finset.sum_insert hP, Int.cast_sub,
    Int.cast_natCast, zpow_sub₀ hq₀, div_eq_mul_inv, ← zpow_neg]
  rw [show (κ P * P.val.natDegree : ℕ) = shiftDegree (κ P) P.val.natDegree from rfl,
    show ((κ P + 1) * P.val.natDegree : ℕ) = shiftDegree (κ P + 1) P.val.natDegree from rfl]
  generalize (∏ Q ∈ S, factor q (κ Q) Q.val.natDegree) = A
  generalize (∑ Q ∈ S, moment q (κ Q) Q.val.natDegree) = B
  rw [moment]
  field_simp [hf]
  unfold factor
  ring

-- The counting function and its main term satisfy the same recurrence under prime insertion.
open Classical in
private theorem finite_error [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (MonicPrime F)) (n : ℤ),
      |pairCount κ S n - mainTerm (Fintype.card F) κ S n| ≤
        C * (Fintype.card F : ℝ) ^ (s * n) *
          ∏ P ∈ S, (1 + majorant (Fintype.card F) s (κ P) P.val.natDegree) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by
    change 2 ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq₀ : 0 < q := by linarith
  obtain ⟨C, hC, hbase⟩ := empty_error κ hs hs₁
  refine ⟨C, hC, ?_⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa [mainTerm, mcount] using hbase
  | @insert P S hP ih =>
    intro n
    let k := κ P
    let d := P.val.natDegree
    let m := shiftDegree k d
    let e := shiftDegree (k + 1) d
    let err (j : ℤ) := pairCount κ S j - mainTerm q κ S j
    let T := ∏ Q ∈ S, (1 + majorant q s (κ Q) Q.val.natDegree)
    have hshift (j : ℕ) : q ^ (s * ((n - (j : ℤ) : ℤ) : ℝ)) =
        q ^ (s * (n : ℝ)) * q ^ (-s * (j : ℝ)) := by
      rw [← Real.rpow_add hq₀, Int.cast_sub, Int.cast_natCast]
      congr 1
      ring
    have hk : 0 < κ P := lt_of_lt_of_le (by decide) (hκ P P.property.1 P.property.2)
    rw [pairCount_insert κ S P hP, mainTerm_insert hq κ S P hP hk, Finset.prod_insert hP]
    change |pairCount κ S n - (k + 1 : ℝ) * pairCount κ S (n - m) +
        (k : ℝ) * pairCount κ S (n - e) -
        (mainTerm q κ S n - (k + 1 : ℝ) * mainTerm q κ S (n - m) +
          (k : ℝ) * mainTerm q κ S (n - e))| ≤
      C * q ^ (s * (n : ℝ)) * ((1 + majorant q s k d) * T)
    rw [show _ - _ = err n - (k + 1 : ℝ) * err (n - m) +
        (k : ℝ) * err (n - e) by dsimp [err]; ring]
    calc
      _ ≤ |err n| + (k + 1 : ℝ) * |err (n - m)| + (k : ℝ) * |err (n - e)| := by
        apply (abs_add_le ..).trans
        have hka : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
        have hka' : |(k + 1 : ℝ)| = (k + 1 : ℝ) := abs_of_nonneg (by positivity)
        rw [abs_mul (k : ℝ), hka]
        have ht := abs_sub_le (err n) 0 ((k + 1 : ℝ) * err (n - m))
        simp only [sub_zero, zero_sub, abs_neg, abs_mul, hka'] at ht
        exact add_le_add ht (le_refl _)
      _ ≤ C * q ^ (s * (n : ℝ)) * T +
          (k + 1 : ℝ) * (C * q ^ (s * ((n - (m : ℤ) : ℤ) : ℝ)) * T) +
          (k : ℝ) * (C * q ^ (s * ((n - (e : ℤ) : ℤ) : ℝ)) * T) := by
        gcongr
        · exact ih n
        · exact ih (n - m)
        · exact ih (n - e)
      _ = _ := by rw [hshift, hshift, majorant]; ring

/-- **Summability by prime degree.** Over a field with $q$ elements, the weights
$q^{-t\deg P}$ are summable over monic irreducibles $P$ for $t>1$. -/
public theorem summable_monicPrime_degree [Fintype F] {t : ℝ} (ht : 1 < t) :
    Summable fun P : {P : F[X] // P.Monic ∧ Irreducible P} =>
      (Fintype.card F : ℝ) ^ (-t * (P.val.natDegree : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0 < q := by linarith
  let e : MonicPoly F ≃ Σ n : ℕ, Fin n → F :=
    (show MonicPoly F ≃ Σ n : ℕ, {f : F[X] // f.Monic ∧ f.natDegree = n} from
      { toFun := fun f => ⟨f.val.natDegree, f.val, f.property, rfl⟩
        invFun := fun f => ⟨f.2.val, f.2.property.1⟩
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨n, f, hm, rfl⟩; rfl }).trans
      (Equiv.sigmaCongrRight fun n =>
        (monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv)
  have hg : Summable fun n : ℕ => (q ^ (1 - t)) ^ n :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  have he : Summable fun a : Σ n : ℕ, Fin n → F => q ^ (-t * (a.1 : ℝ)) := by
    apply (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg hq₀.le _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    convert hg using 1
    funext n
    rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_add hq₀, ← Real.rpow_mul_natCast hq₀.le]
    congr 1
    ring
  exact (he.comp_injective e.injective).comp_injective
    (i := fun P : MonicPrime F => (⟨P.val, P.property.1⟩ : MonicPoly F))
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : MonicPoly F → F[X]) h))

/-- **Summability by variable-power degree.** Write $D_P=\kappa(P)\deg P$ for a monic
irreducible over a field of size $q$. If $s>0$ and $s\kappa_{\min}>1$, then the weights
$(D_P+1)^2q^{-sD_P}$ are summable over these primes. -/
public theorem summable_monicPrime_kappaDegree [Fintype F] (κ : F[X] → ℕ) {s : ℝ}
    (hs : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable fun P : {P : F[X] // P.Monic ∧ Irreducible P} =>
      let D := κ P * P.val.natDegree
      ((D : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (-s * (D : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0 < q := by linarith
  have hk : (0 : ℝ) < kappaMin κ := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
  let t := (s + 1 / (kappaMin κ : ℝ)) / 2
  have hst : 1 / (kappaMin κ : ℝ) < s := (div_lt_iff₀ hk).mpr hsk
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t < s := by dsimp [t]; linarith
  have htk : 1 < t * (kappaMin κ : ℝ) := (div_lt_iff₀ hk).mp (by dsimp [t]; linarith)
  let r := q ^ (t - s)
  obtain ⟨C, hC, hc⟩ := poly_geom_bound (r := r) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  apply ((summable_monicPrime_degree (F := F) htk).mul_left C).of_nonneg_of_le
    (fun _ => by positivity)
  intro P
  let d := P.val.natDegree
  let m := shiftDegree (κ P) d
  have he : q ^ (-s * (m : ℝ)) = r ^ m * q ^ (-t * (m : ℝ)) := by
    rw [show r = q ^ (t - s) from rfl, ← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_add hq₀]
    congr 1
    ring
  have hkm : (kappaMin κ : ℝ) ≤ κ P := by
    exact_mod_cast kappaMin_le κ P.property.1 P.property.2
  change ((m : ℝ) + 1) ^ 2 * q ^ (-s * (m : ℝ)) ≤ C * q ^ (-(t * kappaMin κ) * d)
  rw [he, ← mul_assoc]
  apply mul_le_mul (hc m) _ (by positivity) hC
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  change -t * ((κ P * d : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith [mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hkm) (Nat.cast_nonneg (α := ℝ) d))]

private theorem local_bounds {q s : ℝ} (hq : 2 ≤ q) (hs : 0 < s) (hs₁ : s ≤ 1)
    {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    let m := shiftDegree k d
    let W := ((m : ℝ) + 1) ^ 2 * q ^ (-s * (m : ℝ))
    majorant q s k d ≤ 2 * W ∧ |factor q k d - 1| ≤ 2 * W ∧ |moment q k d| ≤ 4 * W := by
  let m := shiftDegree k d
  let e := shiftDegree (k + 1) d
  let W := ((m : ℝ) + 1) ^ 2 * q ^ (-s * (m : ℝ))
  change majorant q s k d ≤ 2 * W ∧ |factor q k d - 1| ≤ 2 * W ∧ |moment q k d| ≤ 4 * W
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hkm : (k : ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_right k hd : k ≤ k * d)
  have hme : (m : ℝ) ≤ e := by
    exact_mod_cast (Nat.mul_le_mul_right d (Nat.le_succ k) : k * d ≤ (k + 1) * d)
  have heq : (k : ℝ) * e = (k + 1 : ℝ) * m := by
    dsimp [m, e, shiftDegree]
    push_cast
    ring
  have hsle : q ^ (-s * (e : ℝ)) ≤ q ^ (-s * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq₁ (by nlinarith)
  have hzle : q ^ (-(e : ℤ)) ≤ q ^ (-(m : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, Int.cast_neg, Int.cast_neg,
      Int.cast_natCast, Int.cast_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)
  have hmle : q ^ (-(m : ℤ)) ≤ q ^ (-s * (m : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq₁
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (Nat.cast_nonneg (α := ℝ) m)])
  have hpoly : (k + 1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (m : ℝ)]
  have hpoly' : (k + 1 : ℝ) * m ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkm) (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨?_, ?_, ?_⟩
  · change (k + 1 : ℝ) * q ^ (-s * (m : ℝ)) + k * q ^ (-s * (e : ℝ)) ≤ _
    calc
      _ ≤ ((k + 1 : ℝ) + k) * q ^ (-s * (m : ℝ)) := by
        rw [add_mul ((k : ℝ) + 1) k]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsle (Nat.cast_nonneg k))
      _ ≤ _ := by
        dsimp [W]
        rw [← mul_assoc]
        gcongr
        linarith
  · change |1 - (k + 1 : ℝ) * q ^ (-(m : ℤ)) + k * q ^ (-(e : ℤ)) - 1| ≤ _
    rw [show 1 - (k + 1 : ℝ) * q ^ (-(m : ℤ)) + k * q ^ (-(e : ℤ)) - 1 =
      -(k + 1 : ℝ) * q ^ (-(m : ℤ)) + k * q ^ (-(e : ℤ)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (k + 1 : ℝ)),
      abs_of_nonneg (zpow_nonneg hq₀.le _), abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (zpow_nonneg hq₀.le _)]
    dsimp [W]
    rw [← mul_assoc]
    calc
      _ ≤ ((k + 1 : ℝ) + k) * q ^ (-s * (m : ℝ)) := by
        rw [add_mul ((k : ℝ) + 1) k]
        exact add_le_add (mul_le_mul_of_nonneg_left hmle (by positivity : 0 ≤ (k + 1 : ℝ)))
          (mul_le_mul_of_nonneg_left (hzle.trans hmle) (Nat.cast_nonneg k))
      _ ≤ _ := by gcongr; linarith
  · change |((k + 1 : ℝ) * m * q ^ (-(m : ℤ)) -
      (k : ℝ) * e * q ^ (-(e : ℤ))) / factor q k d| ≤ _
    have hfac := one_div_four_le_bFreeEulerFactor hq hk hd
    have hfac₀ : 0 < factor q k d := lt_of_lt_of_le (by norm_num) hfac
    have hnum := mul_nonneg (show 0 ≤ (k + 1 : ℝ) * m by positivity) (sub_nonneg.mpr hzle)
    rw [heq, ← mul_sub, abs_div, abs_of_nonneg hnum, abs_of_pos hfac₀]
    apply (div_le_div_of_nonneg_left hnum (by norm_num) hfac).trans
    have hsmall := (sub_le_self (q ^ (-(m : ℤ))) (zpow_nonneg hq₀.le (-(e : ℤ)))).trans hmle
    have hmul := mul_le_mul hpoly' hsmall (sub_nonneg.mpr hzle) (by positivity)
    calc
      _ = 4 * (((k + 1 : ℝ) * m) * (q ^ (-(m : ℤ)) - q ^ (-(e : ℤ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by norm_num)

private theorem factor_moment_eq [Fintype F] (κ : F[X] → ℕ) (P : MonicPrime F)
    (hk : 0 < κ P) :
    let x := fqNorm (P : F[X])
    factor (Fintype.card F) (κ P) P.val.natDegree =
      (1 - (κ P + 1 : ℝ) / x ^ κ P + (κ P : ℝ) / x ^ (κ P + 1)) ∧
    moment (Fintype.card F) (κ P) P.val.natDegree =
      (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (x - 1) /
        (x ^ (κ P + 1) - x * (κ P + 1) + κ P) := by
  let q : ℝ := Fintype.card F
  let k := κ P
  let d := P.val.natDegree
  let x := fqNorm (P : F[X])
  have hq : 2 ≤ q := by
    change 2 ≤ (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0 < q := by linarith
  have hx : x = q ^ d := by simp [x, fqNorm, P.property.1.ne_zero, q, d]
  have hx₀ : 0 < x := hx ▸ (by positivity)
  have hp (j : ℕ) : q ^ (-(shiftDegree j d : ℤ)) = (x ^ j)⁻¹ := by
    rw [zpow_shiftDegree, zpow_neg, zpow_natCast, ← hx, inv_pow]
  have hf : factor q k d = 1 - (k + 1 : ℝ) / x ^ k + k / x ^ (k + 1) := by
    unfold factor
    rw [hp, hp, div_eq_mul_inv, div_eq_mul_inv]
  change _ ∧ moment q k d = (k : ℝ) * (k + 1) * d * (x - 1) /
    (x ^ (k + 1) - x * (k + 1) + k)
  refine ⟨hf, ?_⟩
  have hfac : 0 < factor q k d := (by norm_num : (0 : ℝ) < 1 / 4).trans_le
    (one_div_four_le_bFreeEulerFactor hq hk (prime_degree_pos P))
  have hpow : x ^ (k + 1) * factor q k d = x ^ (k + 1) - x * (k + 1) + k := by
    rw [hf, pow_succ]
    field_simp
  rw [← hpow, moment, hp, hp, pow_succ]
  unfold shiftDegree
  push_cast
  field_simp

private theorem asymptotic_at_exponent [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    (fun N : ℕ => (bFreeDivisorSum κ 2 N : ℝ) -
      (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
        (∏' P : MonicPrime F, factor (Fintype.card F) (κ P) P.val.natDegree) *
        ((N : ℝ) + 1 - 1 / ((Fintype.card F : ℝ) - 1) +
          ∑' P : MonicPrime F, moment (Fintype.card F) (κ P) P.val.natDegree))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ (s * (N : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by
    change 2 ≤ (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0 < q := by linarith
  let A (P : MonicPrime F) := factor q (κ P) P.val.natDegree
  let B (P : MonicPrime F) := moment q (κ P) P.val.natDegree
  let W (P : MonicPrime F) := majorant q s (κ P) P.val.natDegree
  have hk (P : MonicPrime F) : 0 < κ P := by have := hκ P P.property.1 P.property.2; omega
  have hlocal (P : MonicPrime F) := local_bounds hq hs hs₁.le (hk P) (prime_degree_pos P)
  have hsum := summable_monicPrime_kappaDegree κ hs hsk
  have hW : Summable W := (hsum.mul_left 2).of_nonneg_of_le
    (fun P => majorant_nonneg hq₀ (κ P) P.val.natDegree) (fun P => (hlocal P).1)
  have hA : Multipliable A := by
    have h : Summable fun P => ‖A P - 1‖ :=
      (hsum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun P => (hlocal P).2.1)
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable h
  have hB : Summable B := by
    apply Summable.of_norm
    exact (hsum.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) (fun P => (hlocal P).2.2)
  have hWprod : Multipliable fun P => 1 + W P := by
    apply multipliable_one_add_of_summable
    convert hW using 1
    ext P
    exact abs_of_nonneg (majorant_nonneg hq₀ _ _)
  obtain ⟨C, _, hC⟩ := finite_error κ hκ hs hs₁
  apply IsBigO.of_bound (C * ∏' P, (1 + W P))
  filter_upwards [] with N
  have hc := pairCount_eventually κ hκ N
  have hcount : Tendsto (fun S : Finset (MonicPrime F) => pairCount κ S N) atTop
      (nhds (bFreeDivisorSum κ 2 N : ℝ)) :=
    tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)
  have hm : Tendsto (fun S : Finset (MonicPrime F) => mainTerm q κ S N) atTop
      (nhds (q ^ N / (1 - 1 / q) * (∏' P, A P) *
        ((N : ℝ) + 1 - 1 / (q - 1) + ∑' P, B P))) := by
    simpa only [mainTerm, zpow_natCast, Int.cast_natCast, SummationFilter.unconditional_filter]
      using
      (tendsto_const_nhds.mul hA.hasProd).mul (tendsto_const_nhds.add hB.hasSum)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq₀.le _)]
  have hleft := (hcount.sub hm).abs
  have hright := tendsto_const_nhds.mul hWprod.hasProd (f := fun _ : Finset (MonicPrime F) =>
    C * q ^ (s * (N : ℝ)))
  calc
    _ ≤ C * q ^ (s * (N : ℝ)) * (∏' P : MonicPrime F, (1 + W P)) :=
      le_of_tendsto_of_tendsto hleft (by
        simpa only [SummationFilter.unconditional_filter] using hright)
        (Eventually.of_forall fun S => by simpa only [Int.cast_natCast] using hC S (N : ℤ))
    _ = _ := by ring

end Helpers

/-- **Asymptotic for the $B_\kappa$-free sum of the divisor function.** Let $F$ be a finite field
with $q$ elements and let $\kappa$ assign to each polynomial in $F[T]$ a natural number, with
$\kappa(P) \ge 2$ for every monic irreducible $P$. A polynomial $f$ is $B_\kappa$-free when
$P^{\kappa(P)}$ does not divide $f$ for any monic irreducible $P$; $d_2(f)$ is the number of
ordered pairs of monic polynomials with product $f$; $\tilde D_{B_\kappa,2}(N)$ is the sum of
$d_2(f)$ over the $B_\kappa$-free monic $f$ of degree at most $N$; $\kappa_{\min}$ is the minimum
of $\kappa(P)$ over the monic irreducible $P$; and for a monic irreducible $P$ we write
$\kappa_P = \kappa(P)$ and $|P| = q^{\deg P}$ for its norm. Then for every $\varepsilon > 0$, as
$N \to \infty$,
$$
\tilde D_{B_\kappa,2}(N) = \frac{q^N}{1 - 1/q}
\prod_P \left( 1 - \frac{\kappa_P + 1}{|P|^{\kappa_P}} + \frac{\kappa_P}{|P|^{\kappa_P + 1}} \right)
\left( N + 1 - \frac{1}{q - 1} +
\sum_P \frac{\kappa_P (\kappa_P + 1) \deg(P) (|P| - 1)}{|P|^{\kappa_P + 1} - |P| (\kappa_P + 1) +
\kappa_P} \right) + O\left( q^{(1/\kappa_{\min} + \varepsilon) N} \right),
$$
where the product and the sum run over the monic irreducible polynomials $P$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 1, second formula
(`integers-2026-A80-thm-1`). -/
public theorem bFreeDivisorSum_two_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (bFreeDivisorSum κ 2 N : ℝ) -
        (Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ)) *
          (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
              (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
          ((N : ℝ) + 1 - 1 / ((Fintype.card F : ℝ) - 1) +
            ∑' P : {P : F[X] // P.Monic ∧ Irreducible P},
              (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (fqNorm (P : F[X]) - 1) /
                (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P)))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N)
    := by
      let a : ℝ := 1 / (kappaMin κ : ℝ)
      have hk : 2 ≤ kappaMin κ := by
        let : Nonempty (MonicPrime F) := ⟨⟨X, monic_X, irreducible_X⟩⟩
        exact le_ciInf fun P => hκ P P.property.1 P.property.2
      have hkR : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast hk
      have hk₀ : (0 : ℝ) < kappaMin κ := by linarith
      have ha : 0 < a := by dsimp [a]; positivity
      have ha₁ : a < 1 := (div_lt_iff₀ hk₀).mpr (by linarith)
      let s := (a + min 1 (a + ε)) / 2
      have hmin : a < min 1 (a + ε) := lt_min ha₁ (by linarith)
      have hs : a < s := by dsimp [s]; linarith
      have hs₁ : s < 1 := by dsimp [s]; linarith [min_le_left (1 : ℝ) (a + ε)]
      have hsε : s ≤ a + ε := by dsimp [s]; linarith [min_le_right (1 : ℝ) (a + ε)]
      have h := asymptotic_at_exponent κ hκ (ha.trans hs) hs₁ ((div_lt_iff₀ hk₀).mp hs)
      have hq : 1 ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.one_lt_card (α := F)).le
      have hr (P : MonicPrime F) := factor_moment_eq κ P (by
        have := hκ P P.property.1 P.property.2
        omega)
      simp_rw [(hr _).1, (hr _).2] at h
      refine h.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [] with N
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hq
        (mul_le_mul_of_nonneg_right hsε (Nat.cast_nonneg N))

end

end MetaMathlibExt
