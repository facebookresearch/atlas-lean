/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# B-free divisor sums in arithmetic progressions for `h ≤ 2`

`MetaMathlibExt.bFreeDivisorSumMod_isBigO_of_le_two` gives the main term of the sum of the
divisor function `d_h`, for `h = 1` and `h = 2`, over the monic B-free polynomials of bounded
degree in a reduced residue class, with an error smaller by a factor of the degree.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

public section

namespace BFreeDivisorSumModLeTwo

section Helpers

variable {F : Type*} [Field F]

-- Mirrors the private abbreviation of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO`.
private abbrev SievePrime (m : F[X]) := {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m}

-- `MonicPoly`, `MonicPair`, `pairDegree` and `pairFree` follow the private definitions of the same
-- names in `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private abbrev MonicPoly (F : Type*) [Field F] := {f : F[X] // f.Monic}

private abbrev MonicPair (F : Type*) [Field F] := MonicPoly F × MonicPoly F

private def pairDegree (v : MonicPair F) : ℕ := v.1.val.natDegree + v.2.val.natDegree

private def pairFree {m : F[X]} (κ : F[X] → ℕ) (S : Finset (SievePrime m))
    (v : MonicPair F) : Prop :=
  ∀ P ∈ S, ¬ P.val ^ κ P ∣ v.1.val * v.2.val

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem finite_pairs [Finite F] (n : ℤ) :
    {v : MonicPair F | (pairDegree v : ℤ) ≤ n}.Finite := by
  let A : Set (MonicPoly F) := Subtype.val ⁻¹' {f : F[X] | f.Monic ∧ f.natDegree ≤ n.toNat}
  have hA : A.Finite := (finite_monics n.toNat).preimage Subtype.val_injective.injOn
  refine (hA.prod hA).subset ?_
  intro v hv
  change (pairDegree v : ℤ) ≤ n at hv
  unfold pairDegree at hv
  exact ⟨⟨v.1.property, by omega⟩, ⟨v.2.property, by omega⟩⟩

-- No `P ^ κ P` with `P ∈ S` divides the product, which lies in the class of `b` modulo `m`.
private def pairGood {m : F[X]} (κ : F[X] → ℕ) (S : Finset (SievePrime m)) (b : F[X])
    (v : MonicPair F) : Prop :=
  pairFree κ S v ∧ m ∣ v.1.val * v.2.val - b

-- Adapted from the private definition of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private noncomputable def pairCount {m : F[X]} (κ : F[X] → ℕ)
    (S : Finset (SievePrime m)) (b : F[X]) (n : ℤ) : ℝ :=
  Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧ pairGood κ S b v}

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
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

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
open Classical in
private theorem pow_dvd_iff_count {P : F[X]} (hm : P.Monic) (hP : Irreducible P) {f : F[X]}
    (hf : f ≠ 0) (k : ℕ) : P ^ k ∣ f ↔ k ≤ (normalizedFactors f).count P := by
  classical
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hf,
    hm.normalize_eq_self]
  norm_cast

private theorem isCoprime_sievePrime {m : F[X]} (P : SievePrime m) : IsCoprime P.val m :=
  (P.property.2.1.isCoprime_or_dvd m).resolve_right P.property.2.2

-- Multiplying by a unit modulo `m` permutes the residue classes modulo `m`.
private theorem exists_div_residue {m x : F[X]} (hx : IsCoprime x m) (b : F[X]) :
    ∃ r : F[X], (IsCoprime b m → IsCoprime r m) ∧ ∀ w : F[X], m ∣ x * w - b ↔ m ∣ w - r := by
  obtain ⟨u, v, huv⟩ := hx
  refine ⟨u * b, fun hb => IsCoprime.mul_left ⟨x, v, by rw [mul_comm x u]; exact huv⟩ hb,
    fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have he : w - u * b = u * (x * w - b) + m * (v * w) := by linear_combination (-w) * huv
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_right m _)
  · have he : x * w - b = x * (w - u * b) - m * (v * b) := by linear_combination b * huv
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right h x) (dvd_mul_right m _)

private noncomputable def shiftRes {m : F[X]} (P : SievePrime m) (j : ℕ) (b : F[X]) : F[X] :=
  (exists_div_residue ((isCoprime_sievePrime P).pow_left : IsCoprime (P.val ^ j) m) b).choose

private theorem shiftRes_isCoprime {m : F[X]} (P : SievePrime m) (j : ℕ) {b : F[X]}
    (hb : IsCoprime b m) : IsCoprime (shiftRes P j b) m :=
  (exists_div_residue ((isCoprime_sievePrime P).pow_left : IsCoprime (P.val ^ j) m)
    b).choose_spec.1 hb

private theorem dvd_shiftRes_iff {m : F[X]} (P : SievePrime m) (j : ℕ) (b w : F[X]) :
    m ∣ P.val ^ j * w - b ↔ m ∣ w - shiftRes P j b :=
  (exists_div_residue ((isCoprime_sievePrime P).pow_left : IsCoprime (P.val ^ j) m)
    b).choose_spec.2 w

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem pair_shift {m : F[X]} (κ : F[X] → ℕ) (S : Finset (SievePrime m))
    (P : SievePrime m) (hP : P ∉ S) (b : F[X]) (n : ℤ) (i j : ℕ) :
    (Nat.card {v : MonicPair F // (pairDegree v : ℤ) ≤ n ∧
      (pairGood κ S b v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val)} : ℝ) =
      pairCount κ S (shiftRes P (i + j) b) (n - ((i + j) * P.val.natDegree : ℕ)) := by
  let a := P.val ^ i
  let c := P.val ^ j
  have ha : a.Monic := P.property.1.pow _
  have hc : c.Monic := P.property.1.pow _
  let shift (v : MonicPair F) : MonicPair F :=
    (⟨a * v.1.val, ha.mul v.1.property⟩, ⟨c * v.2.val, hc.mul v.2.property⟩)
  have hdeg (v : MonicPair F) : pairDegree (shift v) =
      (i + j) * P.val.natDegree + pairDegree v := by
    simp only [shift, pairDegree, natDegree_mul ha.ne_zero v.1.property.ne_zero,
      natDegree_mul hc.ne_zero v.2.property.ne_zero, a, c, natDegree_pow, add_mul]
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
        (associated_of_dvd_dvd (Q.property.2.1.dvd_symm P.property.2.1 hd) hd))
    have hnd : ¬ Q.val ∣ a * c := by
      intro hd
      rcases Q.property.2.1.prime.dvd_mul.mp hd with h | h
      · exact hnot (Q.property.2.1.prime.dvd_of_dvd_pow h)
      · exact hnot (Q.property.2.1.prime.dvd_of_dvd_pow h)
    change (¬ Q.val ^ κ Q ∣ (a * v.1.val) * (c * v.2.val)) ↔ _
    rw [show (a * v.1.val) * (c * v.2.val) = (a * c) * (v.1.val * v.2.val) by ring]
    classical
    have hac : a * c ≠ 0 := mul_ne_zero ha.ne_zero hc.ne_zero
    have hv : v.1.val * v.2.val ≠ 0 := mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero
    have hzero : (normalizedFactors (a * c)).count Q.val = 0 := by
      have hh := (pow_dvd_iff_count Q.property.1 Q.property.2.1 hac 1).not.mp
        (by simpa using hnd)
      omega
    rw [pow_dvd_iff_count Q.property.1 Q.property.2.1 (mul_ne_zero hac hv),
      normalizedFactors_mul hac hv, Multiset.count_add, hzero, zero_add,
      ← pow_dvd_iff_count Q.property.1 Q.property.2.1 hv]
  have hcong (v : MonicPair F) : m ∣ (shift v).1.val * (shift v).2.val - b ↔
      m ∣ v.1.val * v.2.val - shiftRes P (i + j) b := by
    change m ∣ (a * v.1.val) * (c * v.2.val) - b ↔ _
    rw [show (a * v.1.val) * (c * v.2.val) = P.val ^ (i + j) * (v.1.val * v.2.val) by
      simp only [a, c, pow_add]; ring]
    exact dvd_shiftRes_iff P (i + j) b _
  have hgood (v : MonicPair F) :
      pairGood κ S b (shift v) ↔ pairGood κ S (shiftRes P (i + j) b) v :=
    and_congr (hfree v) (hcong v)
  have hquot {e f : F[X]} (he : e.Monic) (hf : f.Monic) (h : e ∣ f) :
      (f /ₘ e).Monic ∧ e * (f /ₘ e) = f := by
    obtain ⟨g, rfl⟩ := h
    rw [mul_divByMonic_cancel_left _ he]
    exact ⟨he.of_mul_monic_left hf, rfl⟩
  apply congrArg Nat.cast
  apply (Nat.card_congr ?_).symm
  refine
    { toFun := fun ⟨v, hv, hg⟩ => ⟨shift v, ?_, (hgood v).mpr hg, dvd_mul_right _ _,
        dvd_mul_right _ _⟩
      invFun := fun ⟨v, hv, hg, hv₁, hv₂⟩ =>
        let w : MonicPair F := (⟨_, (hquot ha v.1.property hv₁).1⟩,
          ⟨_, (hquot hc v.2.property hv₂).1⟩)
        have hw : shift w = v := Prod.ext
          (Subtype.ext (hquot ha v.1.property hv₁).2) (Subtype.ext (hquot hc v.2.property hv₂).2)
        ⟨w, by
          rw [← hw, hdeg, Nat.cast_add] at hv
          omega, (hgood w).mp (hw ▸ hg)⟩
      left_inv := fun v => Subtype.ext (Prod.ext
        (Subtype.ext (mul_divByMonic_cancel_left _ ha))
        (Subtype.ext (mul_divByMonic_cancel_left _ hc)))
      right_inv := fun v => Subtype.ext (Prod.ext
        (Subtype.ext (hquot ha v.val.1.property v.property.2.2.1).2)
        (Subtype.ext (hquot hc v.val.2.property v.property.2.2.2).2)) }
  rw [hdeg, Nat.cast_add]
  omega

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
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

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
open Classical in
private theorem pairCount_insert [Finite F] {m : F[X]} (κ : F[X] → ℕ)
    (S : Finset (SievePrime m)) (P : SievePrime m) (hP : P ∉ S) (b : F[X]) (n : ℤ) :
    pairCount κ (insert P S) b n =
      pairCount κ S b n -
        (κ P + 1 : ℝ) * pairCount κ S (shiftRes P (κ P) b) (n - (κ P * P.val.natDegree : ℕ)) +
        (κ P : ℝ) * pairCount κ S (shiftRes P (κ P + 1) b)
          (n - ((κ P + 1) * P.val.natDegree : ℕ)) := by
  classical
  let k := κ P
  let d := P.val.natDegree
  let U := (finite_pairs (F := F) n).toFinset
  let A := pairGood κ S b
  let B (v : MonicPair F) := P.val ^ k ∣ v.1.val * v.2.val
  let W (i j : ℕ) (v : MonicPair F) : ℝ :=
    if A v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val then 1 else 0
  have hW (i j : ℕ) : ∑ v ∈ U, W i j v =
      pairCount κ S (shiftRes P (i + j) b) (n - ((i + j) * d : ℕ)) := by
    let D (v : MonicPair F) := pairGood κ S b v ∧ P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val
    calc
      _ = ∑ v ∈ (finite_pairs (F := F) n).toFinset,
          @ite ℝ (D v) (Classical.propDecidable (D v)) 1 0 := by
        apply Finset.sum_congr rfl
        intro v _
        change (if D v then 1 else 0 : ℝ) = _
        by_cases hv : D v <;> simp [hv]
      _ = _ := (card_pairs_eq_sum n D).symm.trans (pair_shift κ S P hP b n i j)
  have hsum (v : MonicPair F) :
      (if pairGood κ (insert P S) b v then 1 else 0 : ℝ) =
        (if A v then 1 else 0 : ℝ) -
          ∑ i ∈ Finset.range (k + 1), W i (k - i) v +
          ∑ i ∈ Finset.range k, W (i + 1) (k - i) v := by
    have hi : pairGood κ (insert P S) b v ↔ ¬B v ∧ A v := by
      simp only [pairGood, pairFree, Finset.forall_mem_insert, A, B, k]
      tauto
    have hb : B v ↔ k ≤ (normalizedFactors v.1.val).count P.val +
        (normalizedFactors v.2.val).count P.val := by
      dsimp only [B]
      rw [pow_dvd_iff_count P.property.1 P.property.2.1
        (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero),
        normalizedFactors_mul v.1.property.ne_zero v.2.property.ne_zero, Multiset.count_add]
    by_cases hv : A v
    · simp only [hi, hv, and_true, W, true_and, hb,
        pow_dvd_iff_count P.property.1 P.property.2.1 v.1.property.ne_zero,
        pow_dvd_iff_count P.property.1 P.property.2.1 v.2.property.ne_zero, ite_true]
      rw [show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring, ← bad_pair_indicator]
      split <;> simp_all
    · simp [hi, hv, W]
  unfold pairCount
  rw [card_pairs_eq_sum n, card_pairs_eq_sum n]
  change (∑ v ∈ U, _) = _
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
    Finset.sum_comm (s := U), ← pairCount]
  simp_rw [hW]
  have h₁ : (∑ i ∈ Finset.range (k + 1),
      pairCount κ S (shiftRes P (i + (k - i)) b) (n - ((i + (k - i)) * d : ℕ))) =
      (k + 1 : ℝ) * pairCount κ S (shiftRes P k b) (n - (k * d : ℕ)) := by
    calc
      _ = ∑ _i ∈ Finset.range (k + 1), pairCount κ S (shiftRes P k b) (n - (k * d : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show i + (k - i) = k by simp at hi; omega]
      _ = _ := by simp
  have h₂ : (∑ i ∈ Finset.range k,
      pairCount κ S (shiftRes P (i + 1 + (k - i)) b) (n - ((i + 1 + (k - i)) * d : ℕ))) =
      (k : ℝ) * pairCount κ S (shiftRes P (k + 1) b) (n - ((k + 1) * d : ℕ)) := by
    calc
      _ = ∑ _i ∈ Finset.range k,
          pairCount κ S (shiftRes P (k + 1) b) (n - ((k + 1) * d : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show i + 1 + (k - i) = k + 1 by simp at hi; omega]
      _ = _ := by simp
  rw [h₁, h₂]
  rfl

-- `shiftDegree`, `factor` and `moment` mirror the private definitions of the same names in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private def shiftDegree (k d : ℕ) : ℕ := k * d

private noncomputable def factor (q : ℝ) (k d : ℕ) : ℝ :=
  1 - (k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ)) +
    (k : ℝ) * q ^ (-(shiftDegree (k + 1) d : ℤ))

private noncomputable def moment (q : ℝ) (k d : ℕ) : ℝ :=
  ((k + 1 : ℝ) * shiftDegree k d * q ^ (-(shiftDegree k d : ℤ)) -
    (k : ℝ) * shiftDegree (k + 1) d * q ^ (-(shiftDegree (k + 1) d : ℤ))) / factor q k d

private noncomputable def majorant (q : ℝ) (k d : ℕ) : ℝ :=
  (k + 1 : ℝ) * (1 + shiftDegree k d) * q ^ (-(shiftDegree k d : ℤ)) +
    (k : ℝ) * (1 + shiftDegree (k + 1) d) * q ^ (-(shiftDegree (k + 1) d : ℤ))

private theorem majorant_nonneg {q : ℝ} (hq : 0 < q) (k d : ℕ) : 0 ≤ majorant q k d := by
  unfold majorant
  positivity

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem factor_geom (x : ℝ) (k : ℕ) :
    1 - (k + 1 : ℝ) * x ^ k + (k : ℝ) * x ^ (k + 1) =
      (1 - x) ^ 2 * ∑ j ∈ Finset.range k, (j + 1 : ℝ) * x ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Nat.cast_succ, pow_succ x (k + 1), pow_succ x k]
    ring

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem zpow_shiftDegree (q : ℝ) (k d : ℕ) :
    q ^ (-(shiftDegree k d : ℤ)) = (q ^ (-(d : ℤ))) ^ k := by
  rw [← zpow_natCast, ← zpow_mul, shiftDegree, Nat.cast_mul]
  congr 1
  ring

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem factor_lower {q : ℝ} (hq : 2 ≤ q) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    1 / 4 ≤ factor q k d := by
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

-- Adapted from the private definition of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private noncomputable def mainTerm {m : F[X]} (q c : ℝ) (κ : F[X] → ℕ)
    (S : Finset (SievePrime m)) (n : ℤ) : ℝ :=
  c * q ^ n * (∏ P ∈ S, factor q (κ P) P.val.natDegree) *
    ((n : ℝ) + ∑ P ∈ S, moment q (κ P) P.val.natDegree)

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
open Classical in
private theorem mainTerm_insert {m : F[X]} {q : ℝ} (hq : 2 ≤ q) (c : ℝ) (κ : F[X] → ℕ)
    (S : Finset (SievePrime m)) (P : SievePrime m) (hP : P ∉ S) (hk : 0 < κ P) (n : ℤ) :
    mainTerm q c κ (insert P S) n =
      mainTerm q c κ S n -
        (κ P + 1 : ℝ) * mainTerm q c κ S (n - (κ P * P.val.natDegree : ℕ)) +
        (κ P : ℝ) * mainTerm q c κ S (n - ((κ P + 1) * P.val.natDegree : ℕ)) := by
  have hq₀ : q ≠ 0 := by linarith
  have hf : factor q (κ P) P.val.natDegree ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (factor_lower hq hk P.property.2.1.natDegree_pos))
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

-- The scale of the error terms: `q ^ n` for `n ≥ 0`, with a linear factor for `n < 0`.
private noncomputable def weight (q : ℝ) (n : ℤ) : ℝ := q ^ n * (1 + ((-n).toNat : ℝ))

private theorem weight_sub_le {q : ℝ} (hq : 0 < q) (n : ℤ) (j : ℕ) :
    weight q (n - j) ≤ (1 + j) * q ^ (-(j : ℤ)) * weight q n := by
  unfold weight
  have hj : ((-(n - (j : ℤ))).toNat : ℝ) ≤ j + (-n).toNat := by
    exact_mod_cast (show (-(n - (j : ℤ))).toNat ≤ j + (-n).toNat by omega)
  have hpos : 0 ≤ q ^ n * q ^ (-(j : ℤ)) := by positivity
  rw [zpow_sub₀ hq.ne', div_eq_mul_inv, ← zpow_neg]
  calc q ^ n * q ^ (-(j : ℤ)) * (1 + ((-(n - (j : ℤ))).toNat : ℝ))
      ≤ q ^ n * q ^ (-(j : ℤ)) * ((1 + j) * (1 + ((-n).toNat : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) (-n).toNat)]
    _ = _ := by ring

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
open Classical in
private theorem finite_error [Fintype F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (c C : ℝ) (hC : 0 ≤ C)
    (hbase : ∀ b : F[X], IsCoprime b m → ∀ n : ℤ,
      |pairCount κ (∅ : Finset (SievePrime m)) b n - c * (Fintype.card F : ℝ) ^ n * n| ≤
        C * weight (Fintype.card F) n) :
    ∀ (S : Finset (SievePrime m)) (b : F[X]), IsCoprime b m → ∀ n : ℤ,
      |pairCount κ S b n - mainTerm (Fintype.card F) c κ S n| ≤
        C * weight (Fintype.card F) n *
          ∏ P ∈ S, (1 + majorant (Fintype.card F) (κ P) P.val.natDegree) := by
  classical
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : (0 : ℝ) < Fintype.card F := by linarith
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b hb n
    simpa [mainTerm] using hbase b hb n
  | @insert P S hP ih =>
    intro b hb n
    let T := ∏ Q ∈ S, (1 + majorant (Fintype.card F) (κ Q) Q.val.natDegree)
    have hT : 0 ≤ T := Finset.prod_nonneg fun Q _ => by
      linarith [majorant_nonneg hq₀ (κ Q) Q.val.natDegree]
    have hk : 0 < κ P := lt_of_lt_of_le (by decide) (hκ P P.property.1 P.property.2.1)
    rw [pairCount_insert κ S P hP b n, mainTerm_insert hq c κ S P hP hk n, Finset.prod_insert hP]
    set k := κ P with hk_def
    set d := P.val.natDegree with hd_def
    have e1 := ih b hb n
    have e2 := ih (shiftRes P k b) (shiftRes_isCoprime P _ hb) (n - (k * d : ℕ))
    have e3 := ih (shiftRes P (k + 1) b) (shiftRes_isCoprime P _ hb) (n - ((k + 1) * d : ℕ))
    have w2 := weight_sub_le hq₀ n (k * d)
    have w3 := weight_sub_le hq₀ n ((k + 1) * d)
    have hw : 0 ≤ weight (Fintype.card F) n := by unfold weight; positivity
    set x := pairCount κ S b n - mainTerm (Fintype.card F) c κ S n
    set y := pairCount κ S (shiftRes P k b) (n - (k * d : ℕ)) -
      mainTerm (Fintype.card F) c κ S (n - (k * d : ℕ))
    set z := pairCount κ S (shiftRes P (k + 1) b) (n - ((k + 1) * d : ℕ)) -
      mainTerm (Fintype.card F) c κ S (n - ((k + 1) * d : ℕ))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc _ = |x - (k + 1 : ℝ) * y + (k : ℝ) * z| := by
          congr 1
          simp only [x, y, z]
          ring
      _ ≤ |x - (k + 1 : ℝ) * y| + |(k : ℝ) * z| := abs_add_le _ _
      _ ≤ |x| + |(k + 1 : ℝ) * y| + |(k : ℝ) * z| := by
          gcongr
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-((k + 1 : ℝ) * y))
      _ = |x| + (k + 1 : ℝ) * |y| + (k : ℝ) * |z| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
            abs_of_nonneg hk0]
      _ ≤ C * weight (Fintype.card F) n * T +
            (k + 1 : ℝ) * (C * weight (Fintype.card F) (n - (k * d : ℕ)) * T) +
            (k : ℝ) * (C * weight (Fintype.card F) (n - ((k + 1) * d : ℕ)) * T) := by
          gcongr
      _ ≤ C * weight (Fintype.card F) n * T +
            (k + 1 : ℝ) * (C * ((1 + ((k * d : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ (-((k * d : ℕ) : ℤ)) * weight (Fintype.card F) n) * T) +
            (k : ℝ) * (C * ((1 + (((k + 1) * d : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ (-(((k + 1) * d : ℕ) : ℤ)) *
                weight (Fintype.card F) n) * T) := by
          gcongr
      _ = C * weight (Fintype.card F) n *
            ((1 + majorant (Fintype.card F) k d) * T) := by
          unfold majorant shiftDegree
          ring

-- The constant of the main term of the two-fold divisor sum in a residue class.
private noncomputable def progConst [Fintype F] (m : F[X]) : ℝ :=
  (∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)) / fqNorm m /
    (1 - 1 / (Fintype.card F : ℝ))

private theorem progConst_pos [Fintype F] {m : F[X]} (hm : m ≠ 0) : 0 < progConst m := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hX : 0 < ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P) := by
    refine finprod_mem_induction (fun x => 0 < x) one_pos (fun _ _ hx hy => mul_pos hx hy) ?_
    intro P hP
    rw [fqNorm, ite_eq_right hP.1.ne_zero, sub_pos]
    exact (div_lt_one (by positivity)).mpr
      (one_lt_pow₀ (by linarith) (hP.2.1.natDegree_pos.ne'))
  have hden : 0 < 1 - 1 / (Fintype.card F : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  unfold progConst
  rw [fqNorm, ite_eq_right hm]
  positivity

-- Mirrors the private definition of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO`.
private noncomputable def geometricCount (q : ℝ) (N d : ℕ) : ℝ :=
  if d ≤ N then (q ^ (N - d + 1) - 1) / (q - 1) else 0

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO`.
private theorem monic_count_real [Fintype F] (N : ℕ) :
    (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N} : ℝ) =
      ((Fintype.card F : ℝ) ^ (N + 1) - 1) / (Fintype.card F - 1) := by
  exact_mod_cast monic_count_natDegree_le (F := F) N

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO`.
private theorem progression_count [Fintype F] {b r : F[X]}
    (hb : b.Monic) (hr : r.degree < b.degree) (N : ℕ) :
    ∃ c : ℕ, c ≤ 1 ∧
      (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r} : ℝ) =
        geometricCount (Fintype.card F) N b.natDegree + c := by
  classical
  let A := {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r}
  let : Finite A := (finite_monics (F := F) N).subset
    (t := {f | f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r}) (fun _ hf => ⟨hf.1, hf.2.1⟩)
  let High := {f : A // b.natDegree ≤ f.val.natDegree}
  let Low := {f : A // ¬ b.natDegree ≤ f.val.natDegree}
  have hrem (f : A) : f.val %ₘ b = r :=
    (modByMonic_eq_of_dvd_sub hb f.property.2.2).trans ((modByMonic_eq_self_iff hb).mpr hr)
  have hlow : Nat.card Low ≤ 1 := by
    have heq (x : Low) : x.val.val = r :=
      ((modByMonic_eq_self_iff hb).mpr
        (degree_lt_degree (Nat.lt_of_not_ge x.property))).symm.trans (hrem x.val)
    have hi : Function.Injective (fun _ : Low => ()) :=
      fun f g _ => Subtype.ext (Subtype.ext ((heq f).trans (heq g).symm))
    simpa using Nat.card_le_card_of_injective _ hi
  refine ⟨Nat.card Low, hlow, ?_⟩
  change (Nat.card A : ℝ) = _
  rw [← Nat.card_congr (Equiv.sumCompl (fun f : A => b.natDegree ≤ f.val.natDegree)),
    Nat.card_sum, Nat.cast_add]
  congr 1
  change (Nat.card High : ℝ) = _
  unfold geometricCount
  by_cases hd : b.natDegree ≤ N
  · rw [ite_eq_left hd]
    let e : {g : F[X] // g.Monic ∧ g.natDegree ≤ N - b.natDegree} ≃ High :=
      { toFun := fun g => by
          have hmul := natDegree_mul hb.ne_zero g.property.1.ne_zero
          have hdeg : r.degree < (b * g.val).degree := hr.trans_le (by
            rw [degree_eq_natDegree hb.ne_zero,
              degree_eq_natDegree (mul_ne_zero hb.ne_zero g.property.1.ne_zero), hmul]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
          have heq := natDegree_add_eq_left_of_degree_lt hdeg
          refine ⟨⟨b * g.val + r, (hb.mul g.property.1).add_of_left hdeg, ?_,
            by simpa only [add_sub_cancel_right] using dvd_mul_right b g.val⟩, ?_⟩
          · rw [heq, hmul]
            have := g.property.2
            omega
          · rw [heq, hmul]
            omega
        invFun := fun f => by
          have hdeg : b.degree ≤ f.val.val.degree := by
            rw [degree_eq_natDegree hb.ne_zero, degree_eq_natDegree f.val.property.1.ne_zero]
            exact WithBot.coe_le_coe.mpr f.property
          refine ⟨f.val.val /ₘ b, ?_, ?_⟩
          · rw [Monic, leadingCoeff_divByMonic_of_monic hb hdeg]
            exact f.val.property.1
          · rw [natDegree_divByMonic _ hb]
            exact Nat.sub_le_sub_right f.val.property.2.1 _
        left_inv := fun g => Subtype.ext
          (div_modByMonic_unique g.val r hb ⟨add_comm _ _, hr⟩).1
        right_inv := fun f => Subtype.ext (Subtype.ext (by
          dsimp
          calc
            b * (f.val.val /ₘ b) + r = f.val.val %ₘ b + b * (f.val.val /ₘ b) :=
              (add_comm _ _).trans (congrArg (· + b * (f.val.val /ₘ b)) (hrem f.val).symm)
            _ = f.val.val := modByMonic_add_div _ _)) }
    rw [← Nat.card_congr e]
    exact monic_count_real _
  · rw [ite_eq_right hd]
    have : IsEmpty High := ⟨fun f => hd (f.property.trans f.val.property.2.1)⟩
    simp

-- The monic `w` of degree at most `D` with `x * w` in the class of `b` modulo `m`.
private theorem fiber_count [Fintype F] {m x : F[X]} (hm : m ≠ 0) (hx : IsCoprime x m)
    (b : F[X]) (D : ℕ) :
    |(Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ D ∧ m ∣ x * w - b} : ℝ) -
        (Fintype.card F : ℝ) ^ (D + 1) /
          (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m.natDegree)| ≤ 1 := by
  classical
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  obtain ⟨r, -, hr⟩ := exists_div_residue hx b
  have hM : (normalize m).Monic := monic_normalize hm
  have hset : ∀ w : F[X], (m ∣ x * w - b) ↔ normalize m ∣ w - r %ₘ normalize m := by
    intro w
    rw [hr w, ← normalize_dvd_iff]
    apply dvd_iff_dvd_of_dvd_sub
    rw [show w - r - (w - r %ₘ normalize m) = r %ₘ normalize m - r by ring]
    exact dvd_modByMonic_sub r _
  obtain ⟨c, hc, hcount⟩ := progression_count hM (degree_modByMonic_lt r hM) D
  have hcard : Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ D ∧ m ∣ x * w - b} =
      Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ D ∧ normalize m ∣ w - r %ₘ normalize m} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w => and_congr_right fun _ =>
      and_congr_right fun _ => hset w)
  rw [hcard, hcount, natDegree_normalize]
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hinv : 1 / ((Fintype.card F : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hq1]
    linarith
  have hinv0 : 0 ≤ 1 / ((Fintype.card F : ℝ) - 1) := by positivity
  unfold geometricCount
  by_cases hd : m.natDegree ≤ D
  · rw [ite_eq_left hd]
    have hpow : (Fintype.card F : ℝ) ^ (D + 1) =
        (Fintype.card F : ℝ) ^ (D - m.natDegree + 1) * (Fintype.card F : ℝ) ^ m.natDegree := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_comm ((Fintype.card F : ℝ) - 1), ← div_div, mul_div_assoc,
      div_self (by positivity), mul_one]
    rw [show ((Fintype.card F : ℝ) ^ (D - m.natDegree + 1) - 1) / ((Fintype.card F : ℝ) - 1) +
        c - (Fintype.card F : ℝ) ^ (D - m.natDegree + 1) / ((Fintype.card F : ℝ) - 1) =
        c - 1 / ((Fintype.card F : ℝ) - 1) by ring]
    rw [abs_le]
    constructor <;> linarith
  · rw [ite_eq_right hd, zero_add]
    have hle : (Fintype.card F : ℝ) ^ (D + 1) ≤ (Fintype.card F : ℝ) ^ m.natDegree :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hT0 : 0 ≤ (Fintype.card F : ℝ) ^ (D + 1) /
        (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m.natDegree) := by positivity
    have hT1 : (Fintype.card F : ℝ) ^ (D + 1) /
        (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m.natDegree) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < Fintype.card F) m.natDegree]
    rw [abs_le]
    constructor <;> linarith

private theorem card_monic_natDegree_eq [Fintype F] (j : ℕ) :
    Nat.card {f : F[X] // f.Monic ∧ f.natDegree = j} = Fintype.card F ^ j := by
  rw [Nat.card_congr ((monicEquivDegreeLT j).trans (degreeLTEquiv F j).toEquiv)]
  simp [Nat.card_eq_fintype_card]

private theorem sum_monics_zpow [Fintype F] (L : ℕ) :
    ∑ w ∈ (finite_monics (F := F) L).toFinset,
      (Fintype.card F : ℝ) ^ (-(w.natDegree : ℤ)) = L + 1 := by
  classical
  have hq₀ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_fiberwise_of_maps_to (g := natDegree) (t := Finset.range (L + 1))
    (fun w hw => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((finite_monics L).mem_toFinset.mp hw).2))]
  have hfib (j : ℕ) (hj : j ∈ Finset.range (L + 1)) :
      ∑ w ∈ (finite_monics (F := F) L).toFinset with w.natDegree = j,
        (Fintype.card F : ℝ) ^ (-(w.natDegree : ℤ)) = 1 := by
    have hjL : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hs : {f : F[X] | f.Monic ∧ f.natDegree = j}.Finite :=
      (finite_monics L).subset fun f hf => ⟨hf.1, hf.2.le.trans hjL⟩
    have hcard : ((finite_monics (F := F) L).toFinset.filter (fun w => w.natDegree = j)).card =
        Fintype.card F ^ j := by
      rw [← card_monic_natDegree_eq j]
      change _ = Nat.card {f : F[X] | f.Monic ∧ f.natDegree = j}
      rw [Nat.card_eq_card_finite_toFinset hs]
      congr 1
      ext f
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hm, -⟩, hd⟩
        exact ⟨hm, hd⟩
      · rintro ⟨hm, hd⟩
        exact ⟨⟨hm, hd ▸ hjL⟩, hd⟩
    rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
      Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  rw [Finset.sum_congr rfl hfib]
  simp

open Classical in
private theorem sum_monics_dvd_zpow [Fintype F] {D : F[X]} (hD : D.Monic) (N : ℕ) :
    ∑ v ∈ (finite_monics (F := F) N).toFinset,
        (if D ∣ v then (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) else 0) =
      if D.natDegree ≤ N then
        (Fintype.card F : ℝ) ^ (-(D.natDegree : ℤ)) * (((N - D.natDegree : ℕ) : ℝ) + 1)
      else 0 := by
  classical
  have hq₀ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_filter]
  split_ifs with hd
  · rw [← sum_monics_zpow (F := F) (N - D.natDegree), Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun w => D * w) (fun v => v /ₘ D) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwm, hwd⟩ := (finite_monics (N - D.natDegree)).mem_toFinset.mp hw
      refine Finset.mem_filter.mpr ⟨(finite_monics N).mem_toFinset.mpr ⟨hD.mul hwm, ?_⟩,
        dvd_mul_right _ _⟩
      rw [natDegree_mul hD.ne_zero hwm.ne_zero]
      omega
    · intro v hv
      obtain ⟨hv', hdv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvm, hvd⟩ := (finite_monics N).mem_toFinset.mp hv'
      obtain ⟨g, rfl⟩ := hdv
      rw [mul_divByMonic_cancel_left _ hD]
      have hgm : g.Monic := hD.of_mul_monic_left hvm
      refine (finite_monics (N - D.natDegree)).mem_toFinset.mpr ⟨hgm, ?_⟩
      rw [natDegree_mul hD.ne_zero hgm.ne_zero] at hvd
      omega
    · intro w _
      exact mul_divByMonic_cancel_left _ hD
    · intro v hv
      obtain ⟨g, rfl⟩ := (Finset.mem_filter.mp hv).2
      rw [mul_divByMonic_cancel_left _ hD]
    · intro w hw
      obtain ⟨hwm, -⟩ := (finite_monics (N - D.natDegree)).mem_toFinset.mp hw
      rw [natDegree_mul hD.ne_zero hwm.ne_zero, Nat.cast_add, neg_add, zpow_add₀ hq₀.ne']
  · apply Finset.sum_eq_zero
    intro v hv
    exfalso
    obtain ⟨hv', hdv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvm, hvd⟩ := (finite_monics N).mem_toFinset.mp hv'
    exact hd ((natDegree_le_of_dvd hdv hvm.ne_zero).trans hvd)

private theorem isCoprime_iff_forall_not_dvd [DecidableEq F] {m v : F[X]} (hm : m ≠ 0)
    (hv : v ≠ 0) :
    IsCoprime v m ↔ ∀ P ∈ (normalizedFactors m).toFinset, ¬ P ∣ v := by
  constructor
  · intro h P hP hPv
    obtain ⟨hirr, -, hPm⟩ :=
      (Polynomial.mem_normalizedFactors_iff hm).mp (Multiset.mem_toFinset.mp hP)
    exact hirr.not_isUnit (h.isUnit_of_dvd' hPv hPm)
  · intro h
    refine isCoprime_of_irreducible_dvd (fun h0 => hv h0.1) fun z hz hzv hzm => ?_
    obtain ⟨P, hP, hzP⟩ := exists_mem_normalizedFactors_of_dvd hm hz hzm
    exact h P (Multiset.mem_toFinset.mpr hP) (hzP.symm.dvd.trans hzv)

private theorem prod_dvd_iff [DecidableEq F] {m v : F[X]} (hm : m ≠ 0) {t : Finset F[X]}
    (ht : t ⊆ (normalizedFactors m).toFinset) :
    (∏ P ∈ t, P) ∣ v ↔ ∀ P ∈ t, P ∣ v := by
  have hmem (P : F[X]) (hP : P ∈ t) : Irreducible P ∧ P.Monic :=
    let h := (Polynomial.mem_normalizedFactors_iff hm).mp (Multiset.mem_toFinset.mp (ht hP))
    ⟨h.1, h.2.1⟩
  constructor
  · intro h P hP
    exact (Finset.dvd_prod_of_mem _ hP).trans h
  · apply Finset.prod_dvd_of_isRelPrime
    intro P hP Q hQ hPQ
    apply (hmem P hP).1.isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hPQ (eq_of_monic_of_associated (hmem P hP).2 (hmem Q hQ).2
      ((hmem P hP).1.associated_of_dvd (hmem Q hQ).1 hd))

-- Inclusion-exclusion over the monic irreducible factors of `m`.
open Classical in
private theorem coprime_indicator_eq {m v : F[X]} (hm : m ≠ 0) (hv : v ≠ 0) :
    (if IsCoprime v m then (1 : ℝ) else 0) =
      ∑ t ∈ (normalizedFactors m).toFinset.powerset,
        (-1 : ℝ) ^ t.card * (if (∏ P ∈ t, P) ∣ v then 1 else 0) := by
  classical
  have h1 : (if IsCoprime v m then (1 : ℝ) else 0) =
      ∏ P ∈ (normalizedFactors m).toFinset, (1 + -(if P ∣ v then (1 : ℝ) else 0)) := by
    by_cases h : IsCoprime v m
    · rw [ite_eq_left h]
      refine (Finset.prod_eq_one fun P hP => ?_).symm
      rw [ite_eq_right ((isCoprime_iff_forall_not_dvd hm hv).mp h P hP)]
      ring
    · rw [ite_eq_right h]
      obtain ⟨P, hP, hPv⟩ : ∃ P ∈ (normalizedFactors m).toFinset, P ∣ v := by
        by_contra hc
        push Not at hc
        exact h ((isCoprime_iff_forall_not_dvd hm hv).mpr hc)
      refine (Finset.prod_eq_zero hP ?_).symm
      rw [ite_eq_left hPv]
      ring
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_neg]
  congr 1
  have hdiv := prod_dvd_iff (v := v) hm (Finset.mem_powerset.mp ht)
  by_cases h : (∏ P ∈ t, P) ∣ v
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun P hP => ite_eq_left (hdiv.mp h P hP)
  · rw [ite_eq_right h]
    obtain ⟨P, hP, hPv⟩ : ∃ P ∈ t, ¬ P ∣ v := by
      by_contra hc
      push Not at hc
      exact h (hdiv.mpr hc)
    exact Finset.prod_eq_zero hP (ite_eq_right hPv)

private theorem finprod_eq_sum_powerset [Fintype F] [DecidableEq F] {m : F[X]} (hm : m ≠ 0) :
    ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P) =
      ∑ t ∈ (normalizedFactors m).toFinset.powerset,
        (-1 : ℝ) ^ t.card * (Fintype.card F : ℝ) ^ (-((∏ P ∈ t, P).natDegree : ℤ)) := by
  have hset : ((normalizedFactors m).toFinset : Set F[X]) =
      {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m} := by
    ext P
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hm,
      Set.mem_ofPred_eq]
    tauto
  have hmem (P : F[X]) (hP : P ∈ (normalizedFactors m).toFinset) : P.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm).mp (Multiset.mem_toFinset.mp hP)).2.1
  rw [← hset, finprod_mem_coe_finset]
  rw [Finset.prod_congr rfl (fun P hP => by
    rw [fqNorm, ite_eq_right (hmem P hP).ne_zero, sub_eq_add_neg])]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_powerset.mp ht
  rw [Finset.prod_neg, natDegree_prod t (fun P => P) (fun P hP => (hmem P (ht' hP)).ne_zero),
    zpow_neg, zpow_natCast, ← Finset.prod_pow_eq_pow_sum]
  simp only [one_div, Finset.prod_inv_distrib]

private theorem coprime_weight_sum [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      |(∑ v ∈ (finite_monics (F := F) N).toFinset,
          (open Classical in
            if IsCoprime v m then (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) else 0)) -
        ((N : ℝ) + 1) *
          ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)| ≤ K := by
  classical
  have hq₁ : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  let T := (normalizedFactors m).toFinset.powerset
  have hmonic (t : Finset F[X]) (ht : t ∈ T) : (∏ P ∈ t, P).Monic :=
    monic_prod_of_monic t _ fun P hP => ((Polynomial.mem_normalizedFactors_iff hm).mp
      (Multiset.mem_toFinset.mp (Finset.mem_powerset.mp ht hP))).2.1
  refine ⟨∑ t ∈ T, ((∏ P ∈ t, P).natDegree : ℝ), by positivity, fun N => ?_⟩
  have hW : (∑ v ∈ (finite_monics (F := F) N).toFinset,
      (if IsCoprime v m then (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) else 0)) =
      ∑ t ∈ T, (-1 : ℝ) ^ t.card *
        ∑ v ∈ (finite_monics (F := F) N).toFinset,
          (if (∏ P ∈ t, P) ∣ v then (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) else 0) := by
    calc _ = ∑ v ∈ (finite_monics (F := F) N).toFinset,
          (if IsCoprime v m then (1 : ℝ) else 0) * (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = ∑ v ∈ (finite_monics (F := F) N).toFinset, ∑ t ∈ T, (-1 : ℝ) ^ t.card *
          (if (∏ P ∈ t, P) ∣ v then (Fintype.card F : ℝ) ^ (-(v.natDegree : ℤ)) else 0) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [coprime_indicator_eq hm ((finite_monics N).mem_toFinset.mp hv).1.ne_zero,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
  rw [hW, finprod_eq_sum_powerset hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [sum_monics_dvd_zpow (hmonic t ht) N]
  set d := (∏ P ∈ t, P).natDegree
  have hz0 : 0 < (Fintype.card F : ℝ) ^ (-(d : ℤ)) := by positivity
  have hz1 : (Fintype.card F : ℝ) ^ (-(d : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hq₁ (by omega)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  split_ifs with hd
  · rw [show (-1 : ℝ) ^ t.card * ((Fintype.card F : ℝ) ^ (-(d : ℤ)) *
        (((N - d : ℕ) : ℝ) + 1)) - ((N : ℝ) + 1) *
        ((-1 : ℝ) ^ t.card * (Fintype.card F : ℝ) ^ (-(d : ℤ))) =
        -((-1 : ℝ) ^ t.card * ((Fintype.card F : ℝ) ^ (-(d : ℤ)) * d)) by
      rw [Nat.cast_sub hd]
      ring]
    rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_pos hz0, abs_of_nonneg hd0]
    nlinarith
  · have hNd : (N : ℝ) + 1 ≤ d := by exact_mod_cast (show N + 1 ≤ d by omega)
    rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N + 1),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hz0]
    nlinarith

private theorem pairCount_empty_eq [Finite F] {m : F[X]} (κ : F[X] → ℕ) (b : F[X]) (N : ℕ) :
    pairCount κ (∅ : Finset (SievePrime m)) b N =
      ∑ x ∈ (finite_monics (F := F) N).toFinset,
        (Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ N - x.natDegree ∧ m ∣ x * w - b} : ℝ) := by
  classical
  let X := {f : F[X] // f.Monic ∧ f.natDegree ≤ N}
  let Y (x : X) :=
    {w : F[X] // w.Monic ∧ w.natDegree ≤ N - x.val.natDegree ∧ m ∣ x.val * w - b}
  let e : {v : MonicPair F //
      (pairDegree v : ℤ) ≤ (N : ℤ) ∧ pairGood κ (∅ : Finset (SievePrime m)) b v} ≃
      Σ x : X, Y x :=
    { toFun := fun v =>
        have h : v.val.1.val.natDegree + v.val.2.val.natDegree ≤ N := by
          have := v.property.1
          unfold pairDegree at this
          omega
        ⟨⟨v.val.1.val, v.val.1.property, by omega⟩,
          ⟨v.val.2.val, v.val.2.property,
            show v.val.2.val.natDegree ≤ N - v.val.1.val.natDegree by omega, v.property.2.2⟩⟩
      invFun := fun xw => ⟨(⟨xw.1.val, xw.1.property.1⟩, ⟨xw.2.val, xw.2.property.1⟩), by
          unfold pairDegree
          have := xw.1.property.2
          have := xw.2.property.2.1
          push_cast
          omega,
        fun P hP => absurd hP (Finset.notMem_empty P), xw.2.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX : Finite X := (finite_monics N).to_subtype
  have hY (x : X) : Finite (Y x) := by
    have hs : {w : F[X] | w.Monic ∧ w.natDegree ≤ N - x.val.natDegree ∧
        m ∣ x.val * w - b}.Finite :=
      (finite_monics (N - x.val.natDegree)).subset fun w hw => ⟨hw.1, hw.2.1⟩
    exact hs.to_subtype
  let := Fintype.ofFinite X
  rw [pairCount, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  exact (Finset.sum_subtype _ (fun _ => (finite_monics N).mem_toFinset)
    (fun x => (Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ N - x.natDegree ∧
      m ∣ x * w - b} : ℝ))).symm

private theorem base_error [Fintype F] {m : F[X]} (hm : m ≠ 0) (κ : F[X] → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : F[X], IsCoprime b m → ∀ n : ℤ,
      |pairCount κ (∅ : Finset (SievePrime m)) b n -
          progConst m * (Fintype.card F : ℝ) ^ n * n| ≤
        C * weight (Fintype.card F) n := by
  classical
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : (0 : ℝ) < Fintype.card F := by linarith
  have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  obtain ⟨K, hK0, hK⟩ := coprime_weight_sum (F := F) hm
  have hc0 : 0 ≤ progConst m := (progConst_pos hm).le
  set X := ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P) with hX
  have hX01 : 0 ≤ X ∧ X ≤ 1 := by
    refine finprod_mem_induction (fun x => 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩) ?_
    intro P hP
    rw [fqNorm, ite_eq_right hP.1.ne_zero]
    have h1 : 1 ≤ (Fintype.card F : ℝ) ^ P.natDegree := one_le_pow₀ (by linarith)
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      exact h1
    · have : 0 ≤ 1 / (Fintype.card F : ℝ) ^ P.natDegree := by positivity
      linarith
  refine ⟨4 + 2 * K + progConst m, by positivity, fun b hb n => ?_⟩
  rcases lt_or_ge n 0 with hn | hn
  · -- Below degree zero there are no pairs.
    have hz : pairCount κ (∅ : Finset (SievePrime m)) b n = 0 := by
      have : IsEmpty {v : MonicPair F //
          (pairDegree v : ℤ) ≤ n ∧ pairGood κ (∅ : Finset (SievePrime m)) b v} :=
        ⟨fun v => by have := v.property.1; omega⟩
      simp [pairCount]
    have habs : |(n : ℝ)| ≤ 1 + ((-n).toNat : ℝ) := by
      have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have h2 : ((-n).toNat : ℝ) = -(n : ℝ) := by exact_mod_cast h1
      rw [abs_of_neg (by exact_mod_cast hn), ← h2]
      linarith
    have hpow : 0 < (Fintype.card F : ℝ) ^ n := zpow_pos hq₀ n
    rw [hz, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos hpow]
    unfold weight
    have hw0 : (0 : ℝ) ≤ 1 + ((-n).toNat : ℝ) := by positivity
    calc progConst m * (Fintype.card F : ℝ) ^ n * |(n : ℝ)|
        ≤ progConst m * (Fintype.card F : ℝ) ^ n * (1 + ((-n).toNat : ℝ)) := by gcongr
      _ ≤ (4 + 2 * K + progConst m) * ((Fintype.card F : ℝ) ^ n * (1 + ((-n).toNat : ℝ))) := by
          nlinarith [mul_nonneg hpow.le hw0]
  · -- From degree zero on, count the second factor in each residue class.
    lift n to ℕ using hn with N
    have hw : weight (Fintype.card F) (N : ℤ) = (Fintype.card F : ℝ) ^ N := by simp [weight]
    rw [hw, zpow_natCast, Int.cast_natCast, pairCount_empty_eq κ b N]
    set q : ℝ := (Fintype.card F : ℝ) with hq_def
    set A := q ^ (N + 1) / ((q - 1) * q ^ m.natDegree) with hA
    set Mn := (finite_monics (F := F) N).toFinset with hMn
    let g (x : F[X]) : ℝ :=
      Nat.card {w : F[X] // w.Monic ∧ w.natDegree ≤ N - x.natDegree ∧ m ∣ x * w - b}
    let t (x : F[X]) : ℝ := if IsCoprime x m then q ^ (-(x.natDegree : ℤ)) else 0
    have hgt (x : F[X]) (hx : x ∈ Mn) : |g x - A * t x| ≤ 1 := by
      have hdeg : x.natDegree ≤ N := ((finite_monics N).mem_toFinset.mp hx).2
      by_cases hc : IsCoprime x m
      · have e : A * q ^ (-(x.natDegree : ℤ)) =
            q ^ (N - x.natDegree + 1) / ((q - 1) * q ^ m.natDegree) := by
          rw [hA, zpow_neg, zpow_natCast, div_mul_eq_mul_div, ← div_eq_mul_inv]
          congr 1
          rw [div_eq_iff (by positivity), ← pow_add]
          congr 1
          omega
        simp only [t, ite_eq_left hc]
        rw [e]
        exact fiber_count hm hc b (N - x.natDegree)
      · have hg : g x = 0 := by
          simp only [g, Nat.cast_eq_zero, Nat.card_eq_zero]
          left
          refine ⟨fun w => hc ?_⟩
          obtain ⟨u, v, huv⟩ := hb
          obtain ⟨c, hcw⟩ := w.property.2.2
          refine IsCoprime.of_mul_left_left (y := w.val) ⟨u, v - u * c, ?_⟩
          linear_combination huv + u * hcw
        simp only [t, ite_eq_right hc, hg, mul_zero, sub_zero, abs_zero, zero_le_one]
    have hsum : |∑ x ∈ Mn, g x - A * ∑ x ∈ Mn, t x| ≤ Mn.card := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ Mn, |g x - A * t x| ≤ ∑ _x ∈ Mn, (1 : ℝ) := Finset.sum_le_sum hgt
        _ = Mn.card := by simp
    have hcard : (Mn.card : ℝ) ≤ 2 * q ^ N := by
      have h1 : (Mn.card : ℝ) = (q ^ (N + 1) - 1) / (q - 1) := by
        rw [hMn, ← monic_count_real N]
        change _ = (Nat.card {f : F[X] | f.Monic ∧ f.natDegree ≤ N} : ℝ)
        rw [Nat.card_eq_card_finite_toFinset (finite_monics N)]
      rw [h1, div_le_iff₀ hq1, pow_succ]
      nlinarith [pow_pos hq₀ N]
    have hA2 : A ≤ 2 * q ^ N := by
      rw [hA, div_le_iff₀ (by positivity), pow_succ]
      have h1 : 1 ≤ q ^ m.natDegree := one_le_pow₀ (by linarith)
      nlinarith [pow_pos hq₀ N, mul_le_mul_of_nonneg_left h1 (pow_pos hq₀ N).le]
    have hA0 : 0 ≤ A := by positivity
    have hWK := hK N
    have hc_eq : progConst m * q ^ N * (N : ℝ) = A * X * N := by
      rw [progConst, fqNorm, ite_eq_right hm, hA, ← hX, ← hq_def]
      field_simp
      ring
    have ht : ∑ x ∈ Mn, t x = ∑ v ∈ (finite_monics (F := F) N).toFinset,
        (if IsCoprime v m then q ^ (-(v.natDegree : ℤ)) else 0) := rfl
    rw [ht] at hsum
    rw [hc_eq]
    calc |∑ x ∈ Mn, g x - A * X * N|
        = |(∑ x ∈ Mn, g x - A * ∑ v ∈ (finite_monics (F := F) N).toFinset,
              (if IsCoprime v m then q ^ (-(v.natDegree : ℤ)) else 0)) +
            A * ((∑ v ∈ (finite_monics (F := F) N).toFinset,
              (if IsCoprime v m then q ^ (-(v.natDegree : ℤ)) else 0)) - ((N : ℝ) + 1) * X) +
            A * X| := by
          congr 1
          ring
      _ ≤ |∑ x ∈ Mn, g x - A * ∑ v ∈ (finite_monics (F := F) N).toFinset,
              (if IsCoprime v m then q ^ (-(v.natDegree : ℤ)) else 0)| +
            A * |(∑ v ∈ (finite_monics (F := F) N).toFinset,
              (if IsCoprime v m then q ^ (-(v.natDegree : ℤ)) else 0)) - ((N : ℝ) + 1) * X| +
            A * X := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (mul_nonneg hA0 hX01.1)]
          refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
          rw [abs_mul, abs_of_nonneg hA0]
      _ ≤ 2 * q ^ N + 2 * q ^ N * K + 2 * q ^ N * 1 :=
          add_le_add (add_le_add (hsum.trans hcard)
            (mul_le_mul hA2 hWK (abs_nonneg _) (by positivity)))
            (mul_le_mul hA2 hX01.2 hX01.1 (by positivity))
      _ ≤ (4 + 2 * K + progConst m) * q ^ N := by
          nlinarith [pow_pos hq₀ N, mul_nonneg hc0 (pow_pos hq₀ N).le]

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem pairCount_eventually [Finite F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a : F[X]} (ham : IsCoprime a m)
    (N : ℕ) :
    ∀ᶠ S : Finset (SievePrime m) in atTop, pairCount κ S a N = bFreeDivisorSumMod κ 2 N a m := by
  classical
  let B : Set F[X] := {f | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a}
  have hB : B.Finite := (finite_monics N).subset fun _ hf => ⟨hf.1, hf.2.1⟩
  have hS₀ : {P : SievePrime m | P.val.natDegree ≤ N}.Finite :=
    ((finite_monics (F := F) N).preimage Subtype.val_injective.injOn).subset
      fun P hP => ⟨P.property.1, hP⟩
  filter_upwards [eventually_ge_atTop hS₀.toFinset] with S hS
  -- A monic irreducible `p` dividing `m` cannot divide a product in the class of `a`.
  have hfree (v : MonicPair F) (hv : pairDegree v ≤ N) (hva : m ∣ v.1.val * v.2.val - a) :
      pairFree κ S v ↔ IsBFree κ (v.1.val * v.2.val) := by
    refine ⟨fun h p hp hirr hd => ?_, fun h P _ => h P P.property.1 P.property.2.1⟩
    have hk := hκ p hp hirr
    have hpv : p ∣ v.1.val * v.2.val := (dvd_pow_self p (by omega)).trans hd
    have hpm : ¬ p ∣ m := by
      intro hpm
      have hpa : p ∣ a := by
        simpa only [sub_sub_cancel] using dvd_sub hpv (hpm.trans hva)
      exact hirr.not_isUnit (ham.isUnit_of_dvd' hpa hpm)
    let P : SievePrime m := ⟨p, hp, hirr, hpm⟩
    apply h P (hS ?_) hd
    apply hS₀.mem_toFinset.mpr
    change p.natDegree ≤ N
    have hdeg := natDegree_le_of_dvd hd (mul_ne_zero v.1.property.ne_zero v.2.property.ne_zero)
    rw [natDegree_pow, natDegree_mul v.1.property.ne_zero v.2.property.ne_zero] at hdeg
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (hdeg.trans hv)
  let V (f : B) := {v : Fin 2 → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f.val}
  let e : {v : MonicPair F // (pairDegree v : ℤ) ≤ N ∧ pairGood κ S a v} ≃ Σ f : B, V f :=
    { toFun := fun v =>
        have hv : pairDegree v.val ≤ N := by exact_mod_cast v.property.1
        have hd : (v.val.1.val * v.val.2.val).natDegree ≤ N := by
          rw [natDegree_mul v.val.1.property.ne_zero v.val.2.property.ne_zero]
          exact hv
        ⟨⟨_, v.val.1.property.mul v.val.2.property, hd,
          (hfree v.val hv v.property.2.2).mp v.property.2.1, v.property.2.2⟩,
          ⟨![v.val.1.val, v.val.2.val], by
            intro i
            fin_cases i <;> simp [v.val.1.property, v.val.2.property],
            by simp [Fin.prod_univ_two]⟩⟩
      invFun := fun fv =>
        have he : fv.2.val 0 * fv.2.val 1 = fv.1.val := by
          simpa [Fin.prod_univ_two] using fv.2.property.2
        let w : MonicPair F := (⟨_, fv.2.property.1 0⟩, ⟨_, fv.2.property.1 1⟩)
        have hd : pairDegree w ≤ N := by
          simpa [pairDegree, w, natDegree_mul (fv.2.property.1 0).ne_zero
            (fv.2.property.1 1).ne_zero, ← he] using fv.1.property.2.1
        have hwa : m ∣ w.1.val * w.2.val - a := by
          change m ∣ fv.2.val 0 * fv.2.val 1 - a
          rw [he]
          exact fv.1.property.2.2.2
        ⟨w, by exact_mod_cast hd, (hfree w hd hwa).mpr (he ▸ fv.1.property.2.2.1), hwa⟩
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
  have hfin : {v : MonicPair F | (pairDegree v : ℤ) ≤ N ∧ pairGood κ S a v}.Finite :=
    (finite_pairs (F := F) (N : ℤ)).subset fun _ hv => hv.1
  have : Finite {v : MonicPair F // (pairDegree v : ℤ) ≤ N ∧ pairGood κ S a v} := hfin
  have (f : B) : Finite (V f) :=
    Finite.of_injective (fun v => e.symm ⟨f, v⟩) (fun _ _ h => by
      have hh := e.symm.injective h
      simpa using hh)
  let := hB.fintype
  rw [pairCount, Nat.card_congr e, Nat.card_sigma, bFreeDivisorSumMod,
    finsum_mem_eq_finite_toFinset_sum _ hB]
  congr 1
  exact (Finset.sum_subtype _ (fun _ => hB.mem_toFinset) (monicDivisorCount 2)).symm

-- Adapted from the private lemma `summable_sievePrimeWeight` in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO`.
private theorem summable_sieve_rpow [Fintype F] {m : F[X]} (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s)
    (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable fun P : SievePrime m =>
      (Fintype.card F : ℝ) ^ (-s * ((κ P * P.val.natDegree : ℕ) : ℝ)) :=
  (summable_primeWeight κ hs hsk).comp_injective
    (i := fun P : SievePrime m =>
      (⟨P.val, P.property.1, P.property.2.1⟩ : {P : F[X] // P.Monic ∧ Irreducible P}))
    fun _ _ h => Subtype.ext (congrArg
      (Subtype.val : {P : F[X] // P.Monic ∧ Irreducible P} → F[X]) h)

-- Mirrors the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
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

-- Adapted from the private lemma of the same name in
-- `MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO`.
private theorem local_bounds {q : ℝ} (hq : 2 ≤ q) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    let W := ((shiftDegree k d : ℝ) + 1) ^ 2 * q ^ (-(shiftDegree k d : ℤ))
    majorant q k d ≤ 3 * W ∧ |factor q k d - 1| ≤ 2 * W ∧ |moment q k d| ≤ 4 * W := by
  intro W
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hkx : (k : ℝ) ≤ shiftDegree k d := by
    exact_mod_cast (Nat.le_mul_of_pos_right k hd : k ≤ k * d)
  have hyx : (shiftDegree (k + 1) d : ℝ) ≤ 2 * shiftDegree k d := by
    have : (k + 1) * d ≤ 2 * (k * d) := by nlinarith
    exact_mod_cast this
  have heq : (k : ℝ) * shiftDegree (k + 1) d = (k + 1 : ℝ) * shiftDegree k d := by
    simp only [shiftDegree]
    push_cast
    ring
  have hz : q ^ (-(shiftDegree (k + 1) d : ℤ)) ≤ q ^ (-(shiftDegree k d : ℤ)) := by
    apply zpow_le_zpow_right₀ hq₁
    have : shiftDegree k d ≤ shiftDegree (k + 1) d :=
      Nat.mul_le_mul_right d (Nat.le_succ k)
    omega
  have hz0 : 0 ≤ q ^ (-(shiftDegree (k + 1) d : ℤ)) := by positivity
  have hx0 : 0 ≤ q ^ (-(shiftDegree k d : ℤ)) := by positivity
  have hX : (0 : ℝ) ≤ shiftDegree k d := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold majorant
    have h1 : (k + 1 : ℝ) * (1 + shiftDegree k d) ≤ ((shiftDegree k d : ℝ) + 1) ^ 2 := by
      nlinarith
    have h2 : (k : ℝ) * (1 + shiftDegree (k + 1) d) ≤ 2 * ((shiftDegree k d : ℝ) + 1) ^ 2 := by
      nlinarith
    calc (k + 1 : ℝ) * (1 + shiftDegree k d) * q ^ (-(shiftDegree k d : ℤ)) +
          (k : ℝ) * (1 + shiftDegree (k + 1) d) * q ^ (-(shiftDegree (k + 1) d : ℤ))
        ≤ ((shiftDegree k d : ℝ) + 1) ^ 2 * q ^ (-(shiftDegree k d : ℤ)) +
          2 * ((shiftDegree k d : ℝ) + 1) ^ 2 * q ^ (-(shiftDegree k d : ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hx0) (mul_le_mul h2 hz hz0 (by positivity))
      _ = 3 * W := by ring
  · unfold factor
    rw [show 1 - (k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ)) +
        (k : ℝ) * q ^ (-(shiftDegree (k + 1) d : ℤ)) - 1 =
        -((k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ))) +
          (k : ℝ) * q ^ (-(shiftDegree (k + 1) d : ℤ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg hx0, abs_of_nonneg hz0]
    calc (k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ)) +
          (k : ℝ) * q ^ (-(shiftDegree (k + 1) d : ℤ))
        ≤ (k + 1 : ℝ) * q ^ (-(shiftDegree k d : ℤ)) + (k : ℝ) * q ^ (-(shiftDegree k d : ℤ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k))
      _ ≤ 2 * W := by
          simp only [W]
          nlinarith [mul_nonneg (sq_nonneg (shiftDegree k d : ℝ)) hx0, mul_nonneg hX hx0]
  · have hfac := factor_lower hq hk hd
    have hfac₀ : 0 < factor q k d := lt_of_lt_of_le (by norm_num) hfac
    unfold moment
    have hnum : (k + 1 : ℝ) * shiftDegree k d * q ^ (-(shiftDegree k d : ℤ)) -
        (k : ℝ) * shiftDegree (k + 1) d * q ^ (-(shiftDegree (k + 1) d : ℤ)) =
        (k + 1 : ℝ) * shiftDegree k d *
          (q ^ (-(shiftDegree k d : ℤ)) - q ^ (-(shiftDegree (k + 1) d : ℤ))) := by
      rw [show (k : ℝ) * shiftDegree (k + 1) d * q ^ (-(shiftDegree (k + 1) d : ℤ)) =
        ((k : ℝ) * shiftDegree (k + 1) d) * q ^ (-(shiftDegree (k + 1) d : ℤ)) by ring, heq]
      ring
    have hnum0 : 0 ≤ (k + 1 : ℝ) * shiftDegree k d *
        (q ^ (-(shiftDegree k d : ℤ)) - q ^ (-(shiftDegree (k + 1) d : ℤ))) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hz)
    rw [hnum, abs_div, abs_of_nonneg hnum0, abs_of_pos hfac₀]
    apply (div_le_div_of_nonneg_left hnum0 (by norm_num) hfac).trans
    have h1 : (k + 1 : ℝ) * shiftDegree k d ≤ ((shiftDegree k d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : q ^ (-(shiftDegree k d : ℤ)) - q ^ (-(shiftDegree (k + 1) d : ℤ)) ≤
        q ^ (-(shiftDegree k d : ℤ)) := sub_le_self _ hz0
    calc (k + 1 : ℝ) * shiftDegree k d *
          (q ^ (-(shiftDegree k d : ℤ)) - q ^ (-(shiftDegree (k + 1) d : ℤ))) / (1 / 4)
        = 4 * ((k + 1 : ℝ) * shiftDegree k d *
          (q ^ (-(shiftDegree k d : ℤ)) - q ^ (-(shiftDegree (k + 1) d : ℤ)))) := by ring
      _ ≤ 4 * W := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul h1 h2 (sub_nonneg.mpr hz) (by positivity)

private theorem summable_shift_weight [Fintype F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    Summable fun P : SievePrime m =>
      ((shiftDegree (κ P) P.val.natDegree : ℝ) + 1) ^ 2 *
        (Fintype.card F : ℝ) ^ (-(shiftDegree (κ P) P.val.natDegree : ℤ)) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : (0 : ℝ) < Fintype.card F := by linarith
  have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  obtain ⟨C, hC0, hC⟩ := poly_geom_bound (Real.rpow_nonneg hq₀.le (-(1 / 4 : ℝ)))
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num))
  refine ((summable_sieve_rpow (m := m) κ (s := 3 / 4) (by norm_num)
    (by linarith)).mul_left C).of_nonneg_of_le (fun _ => by positivity) (fun P => ?_)
  have e : (Fintype.card F : ℝ) ^ (-(shiftDegree (κ P) P.val.natDegree : ℤ)) =
      ((Fintype.card F : ℝ) ^ (-(1 / 4 : ℝ))) ^ (shiftDegree (κ P) P.val.natDegree) *
        (Fintype.card F : ℝ) ^ (-(3 / 4 : ℝ) * ((κ P * P.val.natDegree : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _), ← Real.rpow_mul hq₀.le,
      ← Real.rpow_add hq₀, ← Real.rpow_intCast]
    congr 1
    simp only [shiftDegree]
    push_cast
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

private theorem summable_local [Fintype F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    Summable (fun P : SievePrime m => majorant (Fintype.card F) (κ P) P.val.natDegree) ∧
      Summable (fun P : SievePrime m => ‖factor (Fintype.card F) (κ P) P.val.natDegree - 1‖) ∧
      Summable (fun P : SievePrime m => moment (Fintype.card F) (κ P) P.val.natDegree) := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hW := summable_shift_weight (m := m) κ hκ
  have hb (P : SievePrime m) := local_bounds hq (k := κ P) (d := P.val.natDegree)
    (by have := hκ P P.property.1 P.property.2.1; omega) P.property.2.1.natDegree_pos
  refine ⟨?_, ?_, ?_⟩
  · exact (hW.mul_left 3).of_nonneg_of_le (fun P => majorant_nonneg (by linarith) _ _)
      (fun P => (hb P).1)
  · exact (hW.mul_left 2).of_nonneg_of_le (fun P => norm_nonneg _)
      (fun P => by rw [Real.norm_eq_abs]; exact (hb P).2.1)
  · exact Summable.of_norm ((hW.mul_left 4).of_nonneg_of_le (fun P => norm_nonneg _)
      (fun P => by rw [Real.norm_eq_abs]; exact (hb P).2.2))

private theorem asymptotic_two [Fintype F] {m : F[X]} (hm : m ≠ 0) (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a : F[X]} (ham : IsCoprime a m) :
    ∃ C : ℝ, ∀ N : ℕ,
      |(bFreeDivisorSumMod κ 2 N a m : ℝ) - progConst m * (Fintype.card F : ℝ) ^ N *
          (∏' P : SievePrime m, factor (Fintype.card F) (κ P) P.val.natDegree) *
          ((N : ℝ) + ∑' P : SievePrime m, moment (Fintype.card F) (κ P) P.val.natDegree)| ≤
        C * (Fintype.card F : ℝ) ^ N := by
  classical
  have hq₀ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  obtain ⟨hW, hA, hB⟩ := summable_local (m := m) κ hκ
  have hAm : Multipliable fun P : SievePrime m =>
      factor (Fintype.card F) (κ P) P.val.natDegree := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hA
  have hWprod : Multipliable fun P : SievePrime m =>
      1 + majorant (Fintype.card F) (κ P) P.val.natDegree := by
    apply multipliable_one_add_of_summable
    convert hW using 1
    ext P
    exact abs_of_nonneg (majorant_nonneg hq₀ _ _)
  obtain ⟨C₀, hC₀, hbase⟩ := base_error hm κ
  have hfin := finite_error κ hκ (progConst m) C₀ hC₀ hbase
  refine ⟨C₀ * ∏' P : SievePrime m, (1 + majorant (Fintype.card F) (κ P) P.val.natDegree),
    fun N => ?_⟩
  have hcount : Tendsto (fun S : Finset (SievePrime m) => pairCount κ S a N) atTop
      (nhds (bFreeDivisorSumMod κ 2 N a m : ℝ)) :=
    tendsto_const_nhds.congr' ((pairCount_eventually κ hκ ham N).mono fun _ h => h.symm)
  have hmain : Tendsto (fun S : Finset (SievePrime m) =>
      mainTerm (Fintype.card F) (progConst m) κ S N) atTop
      (nhds (progConst m * (Fintype.card F : ℝ) ^ N *
        (∏' P : SievePrime m, factor (Fintype.card F) (κ P) P.val.natDegree) *
        ((N : ℝ) + ∑' P : SievePrime m, moment (Fintype.card F) (κ P) P.val.natDegree))) := by
    simpa only [mainTerm, zpow_natCast, Int.cast_natCast, SummationFilter.unconditional_filter]
      using (tendsto_const_nhds.mul hAm.hasProd).mul (tendsto_const_nhds.add hB.hasSum)
  have hright := tendsto_const_nhds.mul hWprod.hasProd (f := fun _ : Finset (SievePrime m) =>
    C₀ * weight (Fintype.card F) N)
  have hweight : weight (Fintype.card F) (N : ℤ) = (Fintype.card F : ℝ) ^ N := by
    simp [weight]
  calc
    _ ≤ C₀ * weight (Fintype.card F) N *
          ∏' P : SievePrime m, (1 + majorant (Fintype.card F) (κ P) P.val.natDegree) :=
      le_of_tendsto_of_tendsto (hcount.sub hmain).abs
        (by simpa only [SummationFilter.unconditional_filter] using hright)
        (Eventually.of_forall fun S => hfin S a ham N)
    _ = _ := by rw [hweight]; ring

private theorem tprod_one_sub_ne_zero [Fintype F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    ∏' P : SievePrime m, (1 - 1 / fqNorm P.val ^ κ P) ≠ 0 := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hk : 1 < (1 : ℝ) * (kappaMin κ : ℝ) := by
    have h := kappaMin_ge_two κ hκ
    exact_mod_cast (show 1 < 1 * kappaMin κ by omega)
  have heq (P : SievePrime m) : 1 / fqNorm P.val ^ κ P =
      (Fintype.card F : ℝ) ^ (-1 * ((κ P * P.val.natDegree : ℕ) : ℝ)) := by
    rw [fqNorm, ite_eq_right P.property.1.ne_zero, neg_one_mul, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← pow_mul, mul_comm (κ P), one_div]
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun P : SievePrime m => -(1 / fqNorm P.val ^ κ P)) ?_ ?_
  · simpa only [← sub_eq_add_neg] using h
  · intro P
    rw [← sub_eq_add_neg, heq, sub_ne_zero]
    refine (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) ?_).ne'
    have hd := P.property.2.1.natDegree_pos
    have hkP := hκ P P.property.1 P.property.2.1
    have : (0 : ℝ) < ((κ P * P.val.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) hd
    linarith
  · simpa only [norm_neg, heq, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card F) _)] using
      summable_sieve_rpow (m := m) κ one_pos hk

private theorem tprod_factor_ne_zero [Fintype F] {m : F[X]} (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    ∏' P : SievePrime m, factor (Fintype.card F) (κ P) P.val.natDegree ≠ 0 := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun P : SievePrime m => factor (Fintype.card F) (κ P) P.val.natDegree - 1) ?_
    (summable_local (m := m) κ hκ).2.1
  · simpa only [add_sub_cancel] using h
  · intro P
    rw [add_sub_cancel]
    have hkP := hκ P P.property.1 P.property.2.1
    exact (lt_of_lt_of_le (by norm_num) (factor_lower hq (by omega)
      P.property.2.1.natDegree_pos)).ne'

private theorem factor_eq_choose [Fintype F] {m : F[X]} (κ : F[X] → ℕ) (P : SievePrime m) :
    (1 - 1 / fqNorm (P : F[X]) ^ κ P *
        ((Nat.choose (2 + κ P - 1) (κ P) : ℝ) +
          1 / fqNorm (P : F[X]) * (1 - (Nat.choose (2 + κ P - 1) (κ P) : ℝ)))) =
      factor (Fintype.card F) (κ P) P.val.natDegree := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [show 2 + κ P - 1 = κ P + 1 by omega, Nat.choose_succ_self_right, fqNorm,
    ite_eq_right P.property.1.ne_zero, factor, shiftDegree, shiftDegree, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast]
  have hx : (0 : ℝ) < (Fintype.card F : ℝ) ^ P.val.natDegree := by positivity
  rw [mul_comm (κ P + 1), mul_comm (κ P), pow_mul, pow_mul, pow_succ]
  field_simp
  push_cast
  ring

private theorem exists_natCast_mul_rpow_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, ∀ N : ℕ, (N : ℝ) * q ^ ((3 / 4 : ℝ) * N) ≤ C * q ^ N := by
  have hq₀ : 0 < q := by linarith
  obtain ⟨C, -, hC⟩ := poly_geom_bound (Real.rpow_nonneg hq₀.le (-(1 / 4 : ℝ)))
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num))
  refine ⟨C, fun N => ?_⟩
  have e : q ^ ((3 / 4 : ℝ) * N) = (q ^ (-(1 / 4 : ℝ))) ^ N * q ^ N := by
    rw [← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq₀.le, ← Real.rpow_natCast q N,
      ← Real.rpow_add hq₀]
    congr 1
    ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (hC N)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg (N : ℝ)]

end Helpers

end BFreeDivisorSumModLeTwo

open BFreeDivisorSumModLeTwo

/-- **Asymptotic for B-free divisor sums in progressions when h is at most 2.** Let $F$ be a
finite field with $q$ elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let
$\kappa$ assign a natural number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every
monic irreducible $P$. Let $m \ne 0$ and $a$ be polynomials in $F[T]$ with $a$ coprime to $m$, let
$h \in \{1, 2\}$, and let $\tilde D_{\kappa,h}(N, a, m)$ be the sum of $d_h(f)$ over the monic
$B_\kappa$-free $f$ of degree at most $N$ with $f \equiv a \pmod m$, where $d_h(f)$ is the number
of $h$-tuples of monic polynomials with product $f$, and $f$ is $B_\kappa$-free when no
$P^{\kappa(P)}$ with $P$ monic irreducible divides it. Put
$C_P = \binom{h + \kappa(P) - 1}{\kappa(P)}$ and
$$
M(N) = \frac{q^N N^{h-1}}{(h-1)!} \cdot
\frac{\bigl(\prod_{P \mid m} (1 - 1/|P|)\bigr)^{h-1}}{|m| \, (1 - 1/q)}
\prod_{P \nmid m} \Bigl(1 - |P|^{-\kappa(P)} \bigl(C_P + |P|^{-1} (1 - C_P)\bigr)\Bigr),
$$
the products running over the monic irreducible $P$ dividing, respectively not dividing, $m$.
Then $\tilde D_{\kappa,h}(N, a, m) - M(N) = O(M(N)/N)$ as $N \to \infty$.

The paper states this for every $h \ge 1$, but its main term is not correct for $h \ge 3$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 4, cases `h = 1, 2`
(`integers-2026-A80-thm-4`); `Φ` as defined after Theorem 3. -/
public theorem bFreeDivisorSumMod_isBigO_of_le_two {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a m : F[X]}
    (hm : m ≠ 0) (ham : IsCoprime a m) {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
    (fun N : ℕ => (bFreeDivisorSumMod κ h N a m : ℝ) -
        (Fintype.card F : ℝ) ^ N * (N : ℝ) ^ (h - 1) / (h - 1).factorial *
          (∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)) ^ (h - 1) /
          fqNorm m / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P *
              ((Nat.choose (h + κ P - 1) (κ P) : ℝ) +
                1 / fqNorm (P : F[X]) * (1 - (Nat.choose (h + κ P - 1) (κ P) : ℝ)))))
      =O[atTop] fun N : ℕ =>
        (Fintype.card F : ℝ) ^ N * (N : ℝ) ^ (h - 1) / (h - 1).factorial *
          (∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)) ^ (h - 1) /
          fqNorm m / (1 - 1 / (Fintype.card F : ℝ)) *
          (∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P *
              ((Nat.choose (h + κ P - 1) (κ P) : ℝ) +
                1 / fqNorm (P : F[X]) * (1 - (Nat.choose (h + κ P - 1) (κ P) : ℝ))))) / N := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : (0 : ℝ) < Fintype.card F := by linarith
  have hnorm : 0 < fqNorm m := by
    rw [fqNorm, ite_eq_right hm]
    positivity
  have hden : 0 < 1 - 1 / (Fintype.card F : ℝ) := by
    rw [sub_pos, div_lt_one hq₀]
    linarith
  obtain rfl | rfl : h = 1 ∨ h = 2 := by omega
  · -- `h = 1`: the progression count of `bFreeDivisorSumMod_one_isBigO`.
    have hbig := bFreeDivisorSumMod_one_isBigO κ hκ hm ham (ε := 1 / 4) (by norm_num)
    have hE₁0 := tprod_one_sub_ne_zero (m := m) κ hκ
    set E₁ := ∏' P : SievePrime m, (1 - 1 / fqNorm P.val ^ κ P) with hE₁
    have hE : (∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
        (1 - 1 / fqNorm (P : F[X]) ^ κ P *
          ((Nat.choose (1 + κ P - 1) (κ P) : ℝ) +
            1 / fqNorm (P : F[X]) * (1 - (Nat.choose (1 + κ P - 1) (κ P) : ℝ))))) = E₁ := by
      refine tprod_congr fun P => ?_
      rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, sub_self, mul_zero, add_zero,
        mul_one]
    set K := E₁ / ((1 - 1 / (Fintype.card F : ℝ)) * fqNorm m) with hK
    clear_value K
    have hK0 : K ≠ 0 := by
      rw [hK]
      exact div_ne_zero hE₁0 (mul_pos hden hnorm).ne'
    obtain ⟨C, hC⟩ := exists_natCast_mul_rpow_le (q := Fintype.card F) (by linarith)
    have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
    have hexp : 1 / (kappaMin κ : ℝ) + 1 / 4 ≤ 3 / 4 := by
      have : 1 / (kappaMin κ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have hsmall : (fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + 1 / 4) * N))
        =O[atTop] fun N : ℕ => K * (Fintype.card F : ℝ) ^ N / N := by
      refine IsBigO.of_bound (C / |K|) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hpow : (0 : ℝ) < (Fintype.card F : ℝ) ^ N := by positivity
      have hK' : 0 < |K| := abs_pos.mpr hK0
      have hrhs : ‖K * (Fintype.card F : ℝ) ^ N / N‖ = |K| * (Fintype.card F : ℝ) ^ N / N := by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpow, abs_of_pos hN']
      rw [hrhs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + 1 / 4) * N) ≤
          (Fintype.card F : ℝ) ^ ((3 / 4 : ℝ) * N) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right hexp hN'.le)
      have h2 : (Fintype.card F : ℝ) ^ ((3 / 4 : ℝ) * N) ≤ C * (Fintype.card F : ℝ) ^ N / N := by
        rw [le_div_iff₀ hN', mul_comm]
        exact hC N
      calc _ ≤ C * (Fintype.card F : ℝ) ^ N / N := h1.trans h2
        _ = C / |K| * (|K| * (Fintype.card F : ℝ) ^ N / N) := by field_simp
    have hden' := hden.ne'
    have hnorm' := hnorm.ne'
    refine (hbig.trans hsmall).congr' (Eventually.of_forall fun N => ?_)
      (Eventually.of_forall fun N => ?_)
    · simp only [hE, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one]
      field_simp
    · simp only [hE, hK, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one]
      field_simp
  · -- `h = 2`: the two-fold divisor sum.
    set E₂ := ∏' P : SievePrime m, factor (Fintype.card F) (κ P) P.val.natDegree with hE₂
    set T₂ := ∑' P : SievePrime m, moment (Fintype.card F) (κ P) P.val.natDegree with hT₂
    have hE : (∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
        (1 - 1 / fqNorm (P : F[X]) ^ κ P *
          ((Nat.choose (2 + κ P - 1) (κ P) : ℝ) +
            1 / fqNorm (P : F[X]) * (1 - (Nat.choose (2 + κ P - 1) (κ P) : ℝ))))) = E₂ :=
      tprod_congr fun P => factor_eq_choose κ P
    set K := progConst m * E₂ with hK
    clear_value K
    have hK0 : K ≠ 0 := by
      rw [hK]
      exact mul_ne_zero (progConst_pos hm).ne' (tprod_factor_ne_zero κ hκ)
    obtain ⟨C, hC⟩ := asymptotic_two hm κ hκ ham
    have key : (fun N : ℕ => (bFreeDivisorSumMod κ 2 N a m : ℝ) -
          K * (Fintype.card F : ℝ) ^ N * N) =O[atTop]
        fun N : ℕ => K * (Fintype.card F : ℝ) ^ N * N / N := by
      refine IsBigO.of_bound ((|C| + |K * T₂|) / |K|) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hpow : (0 : ℝ) < (Fintype.card F : ℝ) ^ N := by positivity
      have hK' : 0 < |K| := abs_pos.mpr hK0
      have hrhs : ‖K * (Fintype.card F : ℝ) ^ N * N / N‖ = |K| * (Fintype.card F : ℝ) ^ N := by
        rw [mul_div_assoc, div_self hN', mul_one, Real.norm_eq_abs, abs_mul K, abs_of_pos hpow]
      rw [hrhs, Real.norm_eq_abs]
      have h1 := hC N
      rw [show progConst m * (Fintype.card F : ℝ) ^ N * E₂ * ((N : ℝ) + T₂) =
        K * (Fintype.card F : ℝ) ^ N * N + (K * T₂) * (Fintype.card F : ℝ) ^ N by
          rw [hK]; ring] at h1
      calc |(bFreeDivisorSumMod κ 2 N a m : ℝ) - K * (Fintype.card F : ℝ) ^ N * N|
          ≤ |(bFreeDivisorSumMod κ 2 N a m : ℝ) - (K * (Fintype.card F : ℝ) ^ N * N +
              (K * T₂) * (Fintype.card F : ℝ) ^ N)| +
            |(K * (Fintype.card F : ℝ) ^ N * N + (K * T₂) * (Fintype.card F : ℝ) ^ N) -
              K * (Fintype.card F : ℝ) ^ N * N| := abs_sub_le _ _ _
        _ = |(bFreeDivisorSumMod κ 2 N a m : ℝ) - (K * (Fintype.card F : ℝ) ^ N * N +
              (K * T₂) * (Fintype.card F : ℝ) ^ N)| + |K * T₂| * (Fintype.card F : ℝ) ^ N := by
            rw [add_sub_cancel_left, abs_mul (K * T₂), abs_of_pos hpow]
        _ ≤ C * (Fintype.card F : ℝ) ^ N + |K * T₂| * (Fintype.card F : ℝ) ^ N :=
            add_le_add h1 le_rfl
        _ ≤ (|C| + |K * T₂|) * (Fintype.card F : ℝ) ^ N := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C) hpow.le) le_rfl
        _ = (|C| + |K * T₂|) / |K| * (|K| * (Fintype.card F : ℝ) ^ N) := by
            field_simp
    refine key.congr' (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_)
    · simp only [hE, hK, progConst, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one]
      ring
    · simp only [hE, hK, progConst, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one]
      ring

end

end MetaMathlibExt
