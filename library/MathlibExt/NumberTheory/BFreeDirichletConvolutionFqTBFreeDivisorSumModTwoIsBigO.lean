/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.FunctionField.KappaPowMoebius
public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The two-fold divisor sum over B-free polynomials in an arithmetic progression

`MetaMathlibExt.bFreeDivisorSumMod_two_isBigO` gives the Euler-product main term and the error
bound for the sum of the two-fold divisor function over the monic B-free polynomials in a reduced
residue class.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

@[expose] public section

namespace bFreeDivisorSumMod_two_isBigO

variable {F : Type*} [Field F]

/-! ### Counting pairs of monic polynomials -/

private abbrev Irr (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

private abbrev Mon (F : Type*) [Field F] := {f : F[X] // f.Monic}

private abbrev Duo (F : Type*) [Field F] := Mon F × Mon F

private noncomputable def prod2 (v : Duo F) : F[X] := v.1.val * v.2.val

private def deg2 (v : Duo F) : ℕ := v.1.val.natDegree + v.2.val.natDegree

private theorem finite_deg2 [Finite F] (n : ℤ) : {v : Duo F | (deg2 v : ℤ) ≤ n}.Finite := by
  have hA := (finite_monics (F := F) n.toNat).preimage
    (f := fun g : Mon F => g.val) Subtype.val_injective.injOn
  refine (hA.prod hA).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, deg2] at hv
  exact ⟨⟨v.1.property, show v.1.val.natDegree ≤ n.toNat by omega⟩,
    ⟨v.2.property, show v.2.val.natDegree ≤ n.toNat by omega⟩⟩

private noncomputable def box [Finite F] (n : ℤ) : Finset (Duo F) := (finite_deg2 n).toFinset

private theorem mem_box [Finite F] {n : ℤ} {v : Duo F} : v ∈ box n ↔ (deg2 v : ℤ) ≤ n :=
  Set.Finite.mem_toFinset _

/-- The product of a pair avoids the prime powers `P ^ κ P` for the primes `P` of `S`. -/
private def avoids (κ : F[X] → ℕ) (S : Finset (Irr F)) (f : F[X]) : Prop :=
  ∀ P ∈ S, ¬ P.val ^ κ P ∣ f

open Classical in
/-- Pairs of total degree at most `n` whose product avoids `S` and satisfies `R`. -/
private noncomputable def cnt [Finite F] (κ : F[X] → ℕ) (S : Finset (Irr F)) (n : ℤ)
    (R : F[X] → Prop) : ℝ :=
  ((box n).filter fun v => avoids κ S (prod2 v) ∧ R (prod2 v)).card

private theorem cnt_eq_sum [Finite F] (κ : F[X] → ℕ) (S : Finset (Irr F)) (n : ℤ)
    (R : F[X] → Prop) [DecidablePred fun v : Duo F => avoids κ S (prod2 v) ∧ R (prod2 v)] :
    cnt κ S n R = ∑ v ∈ box n, if avoids κ S (prod2 v) ∧ R (prod2 v) then (1 : ℝ) else 0 := by
  classical
  rw [cnt, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun v _ => by congr 1

/-- Peeling off the case `i = 0` and inducting on `a`. -/
private theorem ind_split (a : ℕ) : ∀ k b : ℕ, (if k ≤ a + b then (1 : ℝ) else 0) =
    (∑ i ∈ Finset.range (k + 1), if i ≤ a ∧ k - i ≤ b then (1 : ℝ) else 0) -
      ∑ i ∈ Finset.range k, if i + 1 ≤ a ∧ k - i ≤ b then (1 : ℝ) else 0 := by
  induction a with
  | zero =>
    intro k b
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => ite_eq_right (by omega),
      Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)]
    simp
  | succ a ih =>
    intro k b
    cases k with
    | zero =>
      rw [Finset.sum_range_one, Finset.sum_range_zero]
      simp
    | succ k =>
      have e₁ (i : ℕ) : (i + 1 ≤ a + 1 ∧ k + 1 - (i + 1) ≤ b) = (i ≤ a ∧ k - i ≤ b) :=
        propext (by omega)
      have e₂ (i : ℕ) : (i + 1 + 1 ≤ a + 1 ∧ k + 1 - (i + 1) ≤ b) = (i + 1 ≤ a ∧ k - i ≤ b) :=
        propext (by omega)
      have e₃ : (k + 1 ≤ a + 1 + b) = (k ≤ a + b) := propext (by omega)
      rw [Finset.sum_range_succ',
        Finset.sum_range_succ' (fun i => if i + 1 ≤ a + 1 ∧ k + 1 - i ≤ b then (1 : ℝ) else 0) k]
      simp only [e₁, e₂, e₃]
      simp only [zero_add, Nat.zero_le, true_and, Nat.sub_zero, le_add_iff_nonneg_left]
      rw [ih k b]
      ring

open Classical in
private noncomputable def val (P : Irr F) (f : F[X]) : ℕ := (normalizedFactors f).count P.val

open Classical in
private theorem pow_dvd_iff_val (P : Irr F) {f : F[X]} (hf : f ≠ 0) (i : ℕ) :
    P.val ^ i ∣ f ↔ i ≤ val P f := by
  have h := le_emultiplicity_iff_replicate_le_normalizedFactors (n := i) P.property.2 hf
  rw [← pow_dvd_iff_le_emultiplicity, P.property.1.normalize_eq_self] at h
  rw [h, val, Multiset.le_count_iff_replicate_le]

open Classical in
private theorem val_mul (P : Irr F) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    val P (f * g) = val P f + val P g := by
  simp only [val, normalizedFactors_mul hf hg, Multiset.count_add]

private theorem avoids_pow_mul (κ : F[X] → ℕ) {S : Finset (Irr F)} {P : Irr F} (hP : P ∉ S)
    (e : ℕ) (f : F[X]) : avoids κ S (P.val ^ e * f) ↔ avoids κ S f := by
  refine forall₂_congr fun Q hQ => not_congr ?_
  have hne : Q.val ≠ P.val := fun h => hP (Subtype.ext h ▸ hQ)
  have hcop : IsCoprime (Q.val ^ κ Q) (P.val ^ e) := by
    refine IsCoprime.pow ((Q.property.2.isCoprime_or_dvd P.val).resolve_right fun hd => hne ?_)
    exact eq_of_monic_of_associated Q.property.1 P.property.1
      (Q.property.2.associated_of_dvd P.property.2 hd)
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => h.mul_left _⟩

open Classical in
/-- Pairs divisible by `(P ^ i, P ^ j)` are the shifted pairs of smaller degree. -/
private theorem cnt_shift [Finite F] (κ : F[X] → ℕ) (S : Finset (Irr F)) (P : Irr F)
    (hP : P ∉ S) (n : ℤ) (R : F[X] → Prop) (i j : ℕ) :
    (∑ v ∈ box n, if (avoids κ S (prod2 v) ∧ R (prod2 v)) ∧
        P.val ^ i ∣ v.1.val ∧ P.val ^ j ∣ v.2.val then (1 : ℝ) else 0) =
      cnt κ S (n - ((i + j) * P.val.natDegree : ℕ)) (fun f => R (P.val ^ (i + j) * f)) := by
  have hm (e : ℕ) : (P.val ^ e).Monic := P.property.1.pow e
  have hd (e : ℕ) : (P.val ^ e).natDegree = e * P.val.natDegree := by
    rw [natDegree_pow]
  rw [cnt, ← Finset.natCast_card_filter]
  congr 1
  symm
  refine Finset.card_bij (fun w _ => ((⟨P.val ^ i * w.1.val, (hm i).mul w.1.property⟩ : Mon F),
      (⟨P.val ^ j * w.2.val, (hm j).mul w.2.property⟩ : Mon F))) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_box] at hw ⊢
    have hprod : prod2 ((⟨P.val ^ i * w.1.val, (hm i).mul w.1.property⟩ : Mon F),
        (⟨P.val ^ j * w.2.val, (hm j).mul w.2.property⟩ : Mon F)) =
        P.val ^ (i + j) * prod2 w := by
      simp only [prod2, pow_add]
      ring
    refine ⟨?_, ⟨?_, ?_⟩, dvd_mul_right _ _, dvd_mul_right _ _⟩
    · simp only [deg2, natDegree_mul (hm i).ne_zero w.1.property.ne_zero,
        natDegree_mul (hm j).ne_zero w.2.property.ne_zero, hd] at hw ⊢
      have := hw.1
      push_cast at this ⊢
      linarith
    · rw [hprod, avoids_pow_mul κ hP]
      exact hw.2.1
    · rw [hprod]
      exact hw.2.2
  · intro w₁ _ w₂ _ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (hm i).ne_zero h.1))
      (Subtype.ext (mul_left_cancel₀ (hm j).ne_zero h.2))
  · intro v hv
    simp only [Finset.mem_filter, mem_box] at hv
    obtain ⟨hdeg, ⟨hav, hR⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hv
    have hc₁m : c₁.Monic := (hm i).of_mul_monic_left (hc₁ ▸ v.1.property)
    have hc₂m : c₂.Monic := (hm j).of_mul_monic_left (hc₂ ▸ v.2.property)
    have hprod : prod2 v = P.val ^ (i + j) * (c₁ * c₂) := by
      rw [prod2, hc₁, hc₂, pow_add]
      ring
    refine ⟨(⟨c₁, hc₁m⟩, ⟨c₂, hc₂m⟩), ?_, Prod.ext (Subtype.ext hc₁.symm) (Subtype.ext hc₂.symm)⟩
    simp only [Finset.mem_filter, mem_box]
    refine ⟨?_, ?_, ?_⟩
    · have h₁ := congrArg natDegree hc₁
      have h₂ := congrArg natDegree hc₂
      rw [natDegree_mul (hm i).ne_zero hc₁m.ne_zero, hd] at h₁
      rw [natDegree_mul (hm j).ne_zero hc₂m.ne_zero, hd] at h₂
      simp only [deg2] at hdeg ⊢
      push_cast at hdeg ⊢
      rw [h₁, h₂] at hdeg
      push_cast at hdeg
      linarith
    · rw [hprod, avoids_pow_mul κ hP] at hav
      exact hav
    · rw [hprod] at hR
      exact hR

open Classical in
/-- Removing the pairs whose product is divisible by `P ^ κ P`. -/
private theorem cnt_insert [Finite F] (κ : F[X] → ℕ) (S : Finset (Irr F)) (P : Irr F)
    (hP : P ∉ S) (n : ℤ) (R : F[X] → Prop) :
    cnt κ (insert P S) n R = cnt κ S n R -
      (κ P + 1 : ℝ) * cnt κ S (n - (κ P * P.val.natDegree : ℕ)) (fun f => R (P.val ^ κ P * f)) +
      (κ P : ℝ) * cnt κ S (n - ((κ P + 1) * P.val.natDegree : ℕ))
        (fun f => R (P.val ^ (κ P + 1) * f)) := by
  have hind (v : Duo F) :
      (if avoids κ (insert P S) (prod2 v) ∧ R (prod2 v) then (1 : ℝ) else 0) =
        (if avoids κ S (prod2 v) ∧ R (prod2 v) then (1 : ℝ) else 0) -
        (∑ i ∈ Finset.range (κ P + 1), if (avoids κ S (prod2 v) ∧ R (prod2 v)) ∧
          P.val ^ i ∣ v.1.val ∧ P.val ^ (κ P - i) ∣ v.2.val then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.range (κ P), if (avoids κ S (prod2 v) ∧ R (prod2 v)) ∧
          P.val ^ (i + 1) ∣ v.1.val ∧ P.val ^ (κ P - i) ∣ v.2.val then (1 : ℝ) else 0 := by
    have h₁ := v.1.property.ne_zero
    have h₂ := v.2.property.ne_zero
    have hins : avoids κ (insert P S) (prod2 v) ↔
        ¬ κ P ≤ val P v.1.val + val P v.2.val ∧ avoids κ S (prod2 v) := by
      have h := pow_dvd_iff_val P (mul_ne_zero h₁ h₂) (κ P)
      rw [val_mul P h₁ h₂] at h
      simp only [avoids, Finset.forall_mem_insert, prod2] at h ⊢
      rw [h]
    by_cases hA : avoids κ S (prod2 v) ∧ R (prod2 v)
    · have key := ind_split (val P v.1.val) (κ P) (val P v.2.val)
      have hcond : (avoids κ (insert P S) (prod2 v) ∧ R (prod2 v)) ↔
          ¬ (κ P ≤ val P v.1.val + val P v.2.val) := by
        rw [hins]
        tauto
      have hlhs : (if avoids κ (insert P S) (prod2 v) ∧ R (prod2 v) then (1 : ℝ) else 0) =
          1 - if κ P ≤ val P v.1.val + val P v.2.val then 1 else 0 := by
        by_cases hk : κ P ≤ val P v.1.val + val P v.2.val
        · rw [ite_eq_right fun h => hcond.mp h hk, ite_eq_left hk]
          ring
        · rw [ite_eq_left (hcond.mpr hk), ite_eq_right hk]
          ring
      rw [hlhs, key]
      simp only [hA, and_self, true_and, ite_true, pow_dvd_iff_val P h₁, pow_dvd_iff_val P h₂]
      ring
    · have hA' : ¬ (avoids κ (insert P S) (prod2 v) ∧ R (prod2 v)) := by
        rw [hins]
        tauto
      simp only [hA, hA', false_and, ite_false, Finset.sum_const_zero]
      ring
  rw [cnt_eq_sum κ (insert P S), Finset.sum_congr rfl fun v _ => hind v, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := box n), ← cnt_eq_sum]
  simp only [cnt_shift κ S P hP n R]
  have hA : (∑ i ∈ Finset.range (κ P + 1), cnt κ S (n - ((i + (κ P - i)) * P.val.natDegree : ℕ))
      (fun f => R (P.val ^ (i + (κ P - i)) * f))) =
      (κ P + 1 : ℝ) * cnt κ S (n - (κ P * P.val.natDegree : ℕ)) (fun f => R (P.val ^ κ P * f)) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
    simp
  have hB : (∑ i ∈ Finset.range (κ P), cnt κ S (n - ((i + 1 + (κ P - i)) * P.val.natDegree : ℕ))
      (fun f => R (P.val ^ (i + 1 + (κ P - i)) * f))) =
      (κ P : ℝ) * cnt κ S (n - ((κ P + 1) * P.val.natDegree : ℕ))
        (fun f => R (P.val ^ (κ P + 1) * f)) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show i + 1 + (κ P - i) = κ P + 1 by have := Finset.mem_range.mp hi; omega]]
    simp
  rw [hA, hB]

private theorem cnt_of_neg [Finite F] (κ : F[X] → ℕ) (S : Finset (Irr F)) {n : ℤ} (hn : n < 0)
    (R : F[X] → Prop) : cnt κ S n R = 0 := by
  have hbox : box (F := F) n = ∅ := by
    ext v
    simp only [mem_box, Finset.notMem_empty, iff_false]
    omega
  simp [cnt, hbox]

/-! ### The main term and its recursion -/

/-- The local factor `1 - (k + 1) x ^ k + k x ^ (k + 1)` at `x = q ^ (-d)`. -/
private noncomputable def fac (q : ℝ) (k d : ℕ) : ℝ :=
  1 - (k + 1 : ℝ) * ((q ^ d)⁻¹) ^ k + (k : ℝ) * ((q ^ d)⁻¹) ^ (k + 1)

/-- The local correction to the linear factor. -/
private noncomputable def mom (q : ℝ) (k d : ℕ) : ℝ :=
  (k : ℝ) * (k + 1) * d * (((q ^ d)⁻¹) ^ k - ((q ^ d)⁻¹) ^ (k + 1)) / fac q k d

/-- The finite Euler product over `S`. -/
private noncomputable def eul (q : ℝ) (κ : F[X] → ℕ) (S : Finset (Irr F)) : ℝ :=
  ∏ P ∈ S, fac q (κ P) P.val.natDegree

/-- The correction from `S` to the linear factor. -/
private noncomputable def cor (q : ℝ) (κ : F[X] → ℕ) (S : Finset (Irr F)) : ℝ :=
  ∑ P ∈ S, mom q (κ P) P.val.natDegree

/-- The main term `c q ^ n / (1 - 1 / q) · ∏_S · (n + 1 - 1 / (q - 1) + L + ∑_S)`. -/
private noncomputable def mt (q c L : ℝ) (κ : F[X] → ℕ) (S : Finset (Irr F)) (n : ℤ) : ℝ :=
  c * (q ^ n / (1 - 1 / q)) * eul q κ S * ((n : ℝ) + 1 - 1 / (q - 1) + L + cor q κ S)

private theorem fac_pos {q : ℝ} (hq : 2 ≤ q) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    1 / 4 ≤ fac q k d := by
  simpa only [fac, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm d] using
    one_div_four_le_bFreeEulerFactor hq hk hd

open Classical in
private theorem mt_insert {q : ℝ} (hq : 2 ≤ q) (c L : ℝ) (κ : F[X] → ℕ) (S : Finset (Irr F))
    (P : Irr F) (hP : P ∉ S) (hk : 0 < κ P) (n : ℤ) :
    mt q c L κ (insert P S) n = mt q c L κ S n -
      (κ P + 1 : ℝ) * mt q c L κ S (n - (κ P * P.val.natDegree : ℕ)) +
      (κ P : ℝ) * mt q c L κ S (n - ((κ P + 1) * P.val.natDegree : ℕ)) := by
  have hq0 : q ≠ 0 := by positivity
  have hf := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
    (fac_pos hq hk P.property.2.natDegree_pos)).ne'
  have hz (j : ℕ) : q ^ (n - (j * P.val.natDegree : ℕ)) =
      q ^ n * ((q ^ P.val.natDegree)⁻¹) ^ j := by
    rw [zpow_sub₀ hq0, zpow_natCast, div_eq_mul_inv, inv_pow, ← pow_mul, mul_comm j]
  have key : fac q (κ P) P.val.natDegree * mom q (κ P) P.val.natDegree =
      (κ P : ℝ) * (κ P + 1) * P.val.natDegree *
        (((q ^ P.val.natDegree)⁻¹) ^ κ P - ((q ^ P.val.natDegree)⁻¹) ^ (κ P + 1)) := by
    rw [mom, mul_div_cancel₀ _ hf]
  have hF : fac q (κ P) P.val.natDegree = 1 - (κ P + 1 : ℝ) * ((q ^ P.val.natDegree)⁻¹) ^ κ P +
      (κ P : ℝ) * ((q ^ P.val.natDegree)⁻¹) ^ (κ P + 1) := rfl
  simp only [mt, eul, cor, Finset.prod_insert hP, Finset.sum_insert hP, hz]
  push_cast
  linear_combination (c * (q ^ n / (1 - 1 / q)) * (∏ Q ∈ S, fac q (κ Q) Q.val.natDegree) *
      ((n : ℝ) + 1 - 1 / (q - 1) + L + ∑ Q ∈ S, mom q (κ Q) Q.val.natDegree)) * hF +
    (c * (q ^ n / (1 - 1 / q)) * ∏ Q ∈ S, fac q (κ Q) Q.val.natDegree) * key

/-! ### The error recursion -/

private noncomputable def maj (q s : ℝ) (k d : ℕ) : ℝ :=
  (k + 1 : ℝ) * q ^ (-(s * (k * d : ℕ))) + (k : ℝ) * q ^ (-(s * ((k + 1) * d : ℕ)))

/-- An error bound for the empty set propagates through every prime that is added. -/
private theorem err_bound [Fintype F] (κ : F[X] → ℕ) (G : Irr F → Prop)
    (hG : ∀ P, G P → 0 < κ P) (good : (F[X] → Prop) → Prop)
    (hgood : ∀ P, G P → ∀ R, good R → ∀ k : ℕ, good fun f => R (P.val ^ k * f))
    {s c L K : ℝ}
    (hbase : ∀ R, good R → ∀ n : ℤ,
      |cnt κ ∅ n R - mt (Fintype.card F) c L κ ∅ n| ≤ K * (Fintype.card F : ℝ) ^ (s * n))
    (S : Finset (Irr F)) (hS : ∀ P ∈ S, G P) (R : F[X] → Prop) (hR : good R) (n : ℤ) :
    |cnt κ S n R - mt (Fintype.card F) c L κ S n| ≤
      K * (Fintype.card F : ℝ) ^ (s * n) *
        ∏ P ∈ S, (1 + maj (Fintype.card F) s (κ P) P.val.natDegree) := by
  classical
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  induction S using Finset.induction_on generalizing R n with
  | empty => simpa using hbase R hR n
  | @insert P S hPS ih =>
    have hGP := hS P (Finset.mem_insert_self P S)
    have hS' : ∀ Q ∈ S, G Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hk := hG P hGP
    rw [cnt_insert κ S P hPS n R, mt_insert hq2 c L κ S P hPS hk n, Finset.prod_insert hPS]
    have h₁ := ih hS' R hR n
    have h₂ := ih hS' _ (hgood P hGP R hR (κ P)) (n - (κ P * P.val.natDegree : ℕ))
    have h₃ := ih hS' _ (hgood P hGP R hR (κ P + 1)) (n - ((κ P + 1) * P.val.natDegree : ℕ))
    have hsplit (j : ℕ) : (Fintype.card F : ℝ) ^ (s * ((n - (j : ℤ) : ℤ) : ℝ)) =
        (Fintype.card F : ℝ) ^ (s * (n : ℝ)) * (Fintype.card F : ℝ) ^ (-(s * (j : ℝ))) := by
      rw [← Real.rpow_add hq0]
      congr 1
      push_cast
      ring
    rw [hsplit] at h₂ h₃
    set E₁ := cnt κ S n R - mt (Fintype.card F) c L κ S n
    set E₂ := cnt κ S (n - (κ P * P.val.natDegree : ℕ)) (fun f => R (P.val ^ κ P * f)) -
      mt (Fintype.card F) c L κ S (n - (κ P * P.val.natDegree : ℕ))
    set E₃ := cnt κ S (n - ((κ P + 1) * P.val.natDegree : ℕ))
        (fun f => R (P.val ^ (κ P + 1) * f)) -
      mt (Fintype.card F) c L κ S (n - ((κ P + 1) * P.val.natDegree : ℕ))
    have hk0 : (0 : ℝ) ≤ κ P := Nat.cast_nonneg _
    calc _ = |E₁ - (κ P + 1 : ℝ) * E₂ + (κ P : ℝ) * E₃| := by congr 1; ring
      _ ≤ |E₁| + (κ P + 1 : ℝ) * |E₂| + (κ P : ℝ) * |E₃| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ κ P + 1)]
        · rw [abs_mul, abs_of_nonneg hk0]
      _ ≤ _ := add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
        (mul_le_mul_of_nonneg_left h₃ hk0)
      _ = _ := by
        unfold maj
        ring

/-! ### The base cases -/

private theorem exists_poly_geom_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * r ^ n ≤ C := by
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2
    (by rwa [Real.norm_of_nonneg hr0.le] : ‖r‖ < 1)
  have hgeom : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n := by
    refine (((summable_nat_add_iff 1).mpr h₂).mul_left r⁻¹).congr fun n => ?_
    have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    calc r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) = ((n : ℝ) + 1) ^ 2 * r ^ n * (r⁻¹ * r) := by
          push_cast
          ring
      _ = _ := by rw [hrr, mul_one]
  exact ⟨_, tsum_nonneg fun n => by positivity, fun n => hgeom.le_tsum n fun j _ => by positivity⟩

/-- Pairs by the degree of the first factor. -/
private theorem card_box [Fintype F] (N : ℕ) :
    ((box (F := F) (N : ℤ)).card : ℝ) = ∑ i ∈ Finset.range (N + 1),
      (Fintype.card F : ℝ) ^ i *
        (((Fintype.card F : ℝ) ^ (N - i + 1) - 1) / ((Fintype.card F : ℝ) - 1)) := by
  classical
  let D (i : ℕ) := {g : F[X] // g.Monic ∧ g.natDegree = i}
  let M (k : ℕ) := {h : F[X] // h.Monic ∧ h.natDegree ≤ k}
  have hD (i : ℕ) : Nat.card (D i) = Fintype.card F ^ i := by
    rw [Nat.card_congr ((monicEquivDegreeLT i).trans (degreeLTEquiv F i).toEquiv)]
    simp
  have hM (k : ℕ) : (Nat.card (M k) : ℝ) =
      ((Fintype.card F : ℝ) ^ (k + 1) - 1) / ((Fintype.card F : ℝ) - 1) := by
    exact_mod_cast monic_count_natDegree_le (F := F) k
  let e : {v : Duo F // v ∈ box (N : ℤ)} ≃ Σ i : Fin (N + 1), D i × M (N - i) :=
    { toFun := fun v => ⟨⟨v.1.1.val.natDegree, by
          have := mem_box.mp v.2
          simp only [deg2] at this
          omega⟩, ⟨v.1.1.val, v.1.1.property, rfl⟩, ⟨v.1.2.val, v.1.2.property, by
          have := mem_box.mp v.2
          simp only [deg2] at this
          change v.1.2.val.natDegree ≤ N - v.1.1.val.natDegree
          omega⟩⟩
      invFun := fun x => ⟨(⟨x.2.1.val, x.2.1.property.1⟩, ⟨x.2.2.val, x.2.2.property.1⟩), by
          rw [mem_box]
          have h₁ := x.2.1.property.2
          have h₂ := x.2.2.property.2
          have h₃ := x.1.isLt
          simp only [deg2]
          omega⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i, hi⟩, ⟨g, hg, hgi⟩, ⟨h, hh, hhd⟩⟩
        change g.natDegree = i at hgi
        subst hgi
        rfl }
  have : ∀ i, Finite (D i) := fun i =>
    Finite.of_equiv _ ((monicEquivDegreeLT i).trans (degreeLTEquiv F i).toEquiv).symm
  have : ∀ k, Finite (M k) := fun k => (finite_monics (F := F) k).to_subtype
  rw [← Nat.card_eq_finsetCard, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (Fintype.card F : ℝ) ^ i *
      (((Fintype.card F : ℝ) ^ (N - i + 1) - 1) / ((Fintype.card F : ℝ) - 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_prod, Nat.cast_mul, hD, hM]
  push_cast
  rfl

/-- All pairs of total degree at most `n`. -/
private theorem base_all [Fintype F] (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ,
      |cnt κ ∅ n (fun _ => True) - mt (Fintype.card F) 1 0 κ ∅ n| ≤
        K * (Fintype.card F : ℝ) ^ (s * n) := by
  classical
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hden : 1 - 1 / q = (q - 1) / q := by field_simp
  obtain ⟨C, hC0, hC⟩ := exists_poly_geom_bound (r := q ^ (s - 1))
    (Real.rpow_pos_of_pos hq0 _) (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  refine ⟨1 / (q - 1) ^ 2 + C * (q / (q - 1)), by positivity, fun n => ?_⟩
  have hmt : mt q 1 0 κ ∅ n = q / (q - 1) * q ^ n * ((n : ℝ) + 1 - 1 / (q - 1)) := by
    simp only [mt, eul, cor, Finset.prod_empty, Finset.sum_empty, hden]
    field_simp
    ring
  rw [hmt]
  rcases lt_or_ge n 0 with hn | hn
  · -- Below degree zero only the main term remains.
    rw [cnt_of_neg _ _ hn, zero_sub, abs_neg]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have hpow : q ^ (-((k : ℤ) + 1)) = q ^ (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)) *
        (q ^ (s - 1)) ^ (k + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      congr 1
      push_cast
      ring
    have hlin : |((-((k : ℤ) + 1) : ℤ) : ℝ) + 1 - 1 / (q - 1)| ≤ (k : ℝ) + 2 := by
      have h₁ : 0 ≤ 1 / (q - 1) := by positivity
      have h₂ : 1 / (q - 1) ≤ 1 := by rw [div_le_one hq1]; linarith
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hbound : ((k : ℝ) + 2) * (q ^ (s - 1)) ^ (k + 1) ≤ C := by
      refine le_trans ?_ (hC (k + 1))
      push_cast
      have h₀ := pow_nonneg (Real.rpow_pos_of_pos hq0 (s - 1)).le (k + 1)
      have h₁ : (k : ℝ) + 2 ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h₁ h₀
    rw [abs_mul, abs_of_nonneg (by positivity), hpow]
    calc q / (q - 1) * (q ^ (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)) * (q ^ (s - 1)) ^ (k + 1)) *
          |((-((k : ℤ) + 1) : ℤ) : ℝ) + 1 - 1 / (q - 1)|
        ≤ q / (q - 1) * (q ^ (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)) * (q ^ (s - 1)) ^ (k + 1)) *
          ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = q / (q - 1) * q ^ (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)) *
          (((k : ℝ) + 2) * (q ^ (s - 1)) ^ (k + 1)) := by ring
      _ ≤ q / (q - 1) * q ^ (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ _ := by
          have := mul_nonneg (one_div_nonneg.mpr (sq_nonneg (q - 1)))
            (Real.rpow_nonneg hq0.le (s * ((-((k : ℤ) + 1) : ℤ) : ℝ)))
          nlinarith
  · -- From degree zero on, the count exceeds the main term by exactly `1 / (q - 1) ^ 2`.
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
    have hcnt : cnt κ ∅ (N : ℤ) (fun _ => True) = ((box (F := F) (N : ℤ)).card : ℝ) := by
      simp [cnt, avoids]
    rw [hcnt, card_box]
    have hsum : ∑ i ∈ Finset.range (N + 1), q ^ i * ((q ^ (N - i + 1) - 1) / (q - 1)) =
        ∑ i ∈ Finset.range (N + 1), (q ^ (N + 1) - q ^ i) / (q - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_div_assoc', mul_sub, mul_one, ← pow_add, show i + (N - i + 1) = N + 1 by omega]
    rw [hsum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      geom_sum_eq (by linarith : q ≠ 1)]
    have hexact : (((N + 1) • q ^ (N + 1) - (q ^ (N + 1) - 1) / (q - 1)) / (q - 1)) -
        q / (q - 1) * q ^ (N : ℤ) * ((((N : ℤ) : ℝ)) + 1 - 1 / (q - 1)) = 1 / (q - 1) ^ 2 := by
      rw [nsmul_eq_mul, zpow_natCast, Int.cast_natCast, pow_succ]
      push_cast
      field_simp
      ring
    rw [hexact, abs_of_pos (by positivity)]
    have h1 : 1 ≤ q ^ (s * ((N : ℤ) : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
    calc 1 / (q - 1) ^ 2 ≤ 1 / (q - 1) ^ 2 + C * (q / (q - 1)) :=
          le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

/-- The monic irreducible divisors of `m`. -/
private noncomputable def divs [Fintype F] (m : F[X]) : Finset (Irr F) := by
  classical
  exact (finite_monics (F := F) m.natDegree).toFinset.subtype
    (fun P => P.Monic ∧ Irreducible P) |>.filter (fun P => P.val ∣ m)

private theorem mem_divs [Fintype F] {m : F[X]} (hm : m ≠ 0) (P : Irr F) :
    P ∈ divs m ↔ P.val ∣ m := by
  classical
  simp only [divs, Finset.mem_filter, Finset.mem_subtype, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h => ⟨P.property.1, natDegree_le_of_dvd h hm⟩

private theorem set_eq_divs [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m} =
      ((divs m).map (Function.Embedding.subtype _) : Set F[X]) := by
  ext P
  simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨P, h₁, h₂⟩, (mem_divs hm _).mpr h₃, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.property.1, Q.property.2, (mem_divs hm Q).mp hQ⟩

private theorem finprod_divs [Fintype F] {m : F[X]} (hm : m ≠ 0) (g : F[X] → ℝ) :
    ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, g P = ∏ P ∈ divs m, g P.val := by
  rw [set_eq_divs hm, finprod_mem_coe_finset, Finset.prod_map]
  rfl

private theorem finsum_divs [Fintype F] {m : F[X]} (hm : m ≠ 0) (g : F[X] → ℝ) :
    ∑ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, g P = ∑ P ∈ divs m, g P.val := by
  rw [set_eq_divs hm, finsum_mem_coe_finset, Finset.sum_map]
  rfl

private theorem fqNorm_irr [Fintype F] (P : Irr F) :
    fqNorm P.val = (Fintype.card F : ℝ) ^ P.val.natDegree := by
  simp [fqNorm, P.property.1.ne_zero]

private theorem one_lt_fqNorm [Fintype F] (P : Irr F) : 1 < fqNorm P.val := by
  rw [fqNorm_irr]
  exact one_lt_pow₀ (by exact_mod_cast Fintype.one_lt_card (α := F))
    P.property.2.natDegree_pos.ne'

/-- The number of residues modulo `m` coprime to `m`. -/
private noncomputable def totient (m : F[X]) : ℕ :=
  Nat.card {r : F[X] // r.degree < m.degree ∧ IsCoprime r m}

private theorem irr_coprime {P Q : Irr F} (h : P ≠ Q) : IsCoprime P.val Q.val :=
  (P.property.2.isCoprime_or_dvd Q.val).resolve_right fun hd => h (Subtype.ext
    (eq_of_monic_of_associated P.property.1 Q.property.1
      (P.property.2.associated_of_dvd Q.property.2 hd)))

/-- A polynomial is coprime to `m` when no monic irreducible divisor of `m` divides it. -/
private theorem coprime_iff_avoid [Fintype F] {m : F[X]} (hm : m ≠ 0) (f : F[X]) :
    IsCoprime f m ↔ ∀ P ∈ divs m, ¬ P.val ∣ f := by
  constructor
  · intro h P hP hPf
    exact P.property.2.not_isUnit (h.isUnit_of_dvd' hPf ((mem_divs hm P).mp hP))
  · intro h
    refine isCoprime_of_dvd f m (fun h' => hm h'.2) fun z hz hz0 hzf hzm => ?_
    obtain ⟨P, hPm, hP, hPz⟩ := exists_monic_irreducible_factor z hz
    exact h ⟨P, hPm, hP⟩ ((mem_divs hm _).mpr (hPz.trans hzm)) (hPz.trans hzf)

private theorem finite_degreeLT [Finite F] (k : ℕ) : {r : F[X] | r.degree < k}.Finite := by
  have : Finite (degreeLT F k) := Finite.of_injective _ (degreeLTEquiv F k).injective
  exact ((degreeLT F k : Set F[X]).toFinite).subset fun r hr => mem_degreeLT.mpr hr

open Classical in
/-- Residues of degree below `k` avoiding the primes of `T`. -/
private noncomputable def res [Finite F] (T : Finset (Irr F)) (k : ℕ) : ℕ :=
  ((finite_degreeLT (F := F) k).toFinset.filter fun r => ∀ P ∈ T, ¬ P.val ∣ r).card

open Classical in
private theorem res_insert [Finite F] {T : Finset (Irr F)} {P : Irr F} (hP : P ∉ T) {k : ℕ}
    (hk : P.val.natDegree ≤ k) :
    res (insert P T) k + res T (k - P.val.natDegree) = res T k := by
  have hPm := P.property.1
  set d := P.val.natDegree
  have hdeg (r : F[X]) : (P.val * r).degree < k ↔ r.degree < (k - d : ℕ) := by
    rw [degree_mul, degree_eq_natDegree hPm.ne_zero]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [degree_eq_natDegree hr]
      norm_cast
      omega
  have hfree (r : F[X]) : (∀ Q ∈ T, ¬ Q.val ∣ P.val * r) ↔ ∀ Q ∈ T, ¬ Q.val ∣ r := by
    refine forall₂_congr fun Q hQ => not_congr ⟨fun h => ?_, fun h => h.mul_left _⟩
    have hne : Q ≠ P := fun h => hP (h ▸ hQ)
    exact (irr_coprime hne).dvd_of_dvd_mul_left h
  have h₁ : res (insert P T) k = (((finite_degreeLT (F := F) k).toFinset.filter
      fun r => ∀ Q ∈ T, ¬ Q.val ∣ r).filter fun r => ¬ P.val ∣ r).card := by
    rw [res, Finset.filter_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  have h₂ : res T (k - d) = (((finite_degreeLT (F := F) k).toFinset.filter
      fun r => ∀ Q ∈ T, ¬ Q.val ∣ r).filter fun r => P.val ∣ r).card := by
    rw [res]
    refine Finset.card_bij (fun r _ => P.val * r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hr ⊢
      exact ⟨⟨(hdeg r).mpr hr.1, (hfree r).mpr hr.2⟩, dvd_mul_right _ _⟩
    · intro r₁ _ r₂ _ h
      exact mul_left_cancel₀ hPm.ne_zero h
    · intro r hr
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hr
      obtain ⟨⟨hrk, hrT⟩, c, rfl⟩ := hr
      refine ⟨c, ?_, rfl⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨(hdeg c).mp hrk, (hfree c).mp hrT⟩
  rw [h₁, h₂, add_comm, Finset.card_filter_add_card_filter_not, res]

private theorem res_eq [Fintype F] (T : Finset (Irr F)) :
    ∀ k : ℕ, ∑ P ∈ T, P.val.natDegree ≤ k →
      (res T k : ℝ) = (Fintype.card F : ℝ) ^ k *
        ∏ P ∈ T, (1 - ((Fintype.card F : ℝ) ^ P.val.natDegree)⁻¹) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro k _
    have hc : res (∅ : Finset (Irr F)) k = Fintype.card F ^ k := by
      rw [res, Finset.filter_true_of_mem fun _ _ P hP => absurd hP (Finset.notMem_empty P),
        ← Nat.card_eq_finsetCard]
      have : Nat.card (degreeLT F k) = Fintype.card F ^ k := by
        rw [Nat.card_congr (degreeLTEquiv F k).toEquiv]
        simp
      rw [← this]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun r => by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_degreeLT])
    simp [hc]
  | @insert P T hP ih =>
    intro k hk
    rw [Finset.sum_insert hP] at hk
    have h := res_insert (F := F) hP (k := k) (by omega)
    have h₁ := ih k (by omega)
    have h₂ := ih (k - P.val.natDegree) (by omega)
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
    have hpow : (Fintype.card F : ℝ) ^ k =
        (Fintype.card F : ℝ) ^ (k - P.val.natDegree) * (Fintype.card F : ℝ) ^ P.val.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hcast : (res (insert P T) k : ℝ) = res T k - res T (k - P.val.natDegree) := by
      rw [← h]
      push_cast
      ring
    rw [hcast, h₁, h₂, Finset.prod_insert hP, hpow]
    field_simp

private theorem sum_natDegree_divs_le [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    ∑ P ∈ divs m, P.val.natDegree ≤ m.natDegree := by
  have hdvd : ∏ P ∈ divs m, P.val ∣ m :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => irr_coprime hPQ)
      fun P hP => (mem_divs hm P).mp hP
  have hne : ∏ P ∈ divs m, P.val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ => P.property.1.ne_zero
  have := natDegree_le_of_dvd hdvd hm
  rwa [natDegree_prod _ _ fun P _ => P.property.1.ne_zero] at this

private theorem totient_eq [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    (totient m : ℝ) = fqNorm m *
      ∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P) := by
  classical
  have ht : totient m = res (divs m) m.natDegree := by
    rw [totient, res, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    rw [degree_eq_natDegree hm, coprime_iff_avoid hm, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
  rw [ht, res_eq _ _ (sum_natDegree_divs_le hm), finprod_divs hm]
  congr 1
  · simp only [fqNorm, hm, ite_false]
  · refine Finset.prod_congr rfl fun P _ => ?_
    rw [fqNorm_irr, one_div]

private theorem totient_pos [Finite F] {m : F[X]} (hm : m ≠ 0) : (0 : ℝ) < totient m := by
  have := Fintype.ofFinite F
  rw [totient_eq hm, finprod_divs hm]
  refine mul_pos (by simp only [fqNorm, hm, ite_false]; positivity) (Finset.prod_pos fun P _ => ?_)
  have := one_lt_fqNorm P
  rw [sub_pos, div_lt_one (by linarith)]
  exact this

/-- Replace the residue of `f` modulo `M` by that of `u * f`, keeping the higher coefficients. -/
private noncomputable def shiftRes (M u f : F[X]) : F[X] := f + ((u * f) %ₘ M - f %ₘ M)

private theorem shiftRes_degree_lt {M : F[X]} (hM : M.Monic) (u f : F[X]) :
    ((u * f) %ₘ M - f %ₘ M).degree < M.degree :=
  (degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt _ hM) (degree_modByMonic_lt _ hM))

private theorem shiftRes_dvd (M u f : F[X]) :
    M ∣ shiftRes M u f - u * f := by
  have h₁ := modByMonic_add_div f M
  have h₂ := modByMonic_add_div (u * f) M
  exact ⟨f /ₘ M - (u * f) /ₘ M, by unfold shiftRes; linear_combination h₂ - h₁⟩

private theorem shiftRes_inj {M u : F[X]} (hM : M.Monic) (hu : IsCoprime u M) {f g : F[X]}
    (h : shiftRes M u f = shiftRes M u g) : f = g := by
  have hd : M ∣ u * (f - g) := by
    have e : u * (f - g) = (shiftRes M u g - u * g) - (shiftRes M u f - u * f) := by
      rw [h]
      ring
    rw [e]
    exact dvd_sub (shiftRes_dvd M u g) (shiftRes_dvd M u f)
  have hfg := hu.symm.dvd_of_dvd_mul_left hd
  have e : f - g = ((u * g) %ₘ M - g %ₘ M) - ((u * f) %ₘ M - f %ₘ M) := by
    unfold shiftRes at h
    linear_combination h
  have hdeg : (f - g).degree < M.degree := by
    rw [e]
    exact (degree_sub_le _ _).trans_lt
      (max_lt (shiftRes_degree_lt hM u g) (shiftRes_degree_lt hM u f))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hfg hdeg)

private theorem shiftRes_monic {M : F[X]} (hM : M.Monic) (u : F[X]) {f : F[X]} (hf : f.Monic)
    (hd : M.natDegree ≤ f.natDegree) :
    (shiftRes M u f).Monic ∧ (shiftRes M u f).natDegree = f.natDegree := by
  have hlt : ((u * f) %ₘ M - f %ₘ M).degree < f.degree :=
    (shiftRes_degree_lt hM u f).trans_le (by
      rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd)
  exact ⟨hf.add_of_left hlt, natDegree_add_eq_left_of_degree_lt hlt⟩

/-- A pair with a factor of degree at least `deg M`; the other pairs are low. -/
private def high (M : F[X]) (v : Duo F) : Prop :=
  M.natDegree ≤ v.1.val.natDegree ∨ M.natDegree ≤ v.2.val.natDegree

open Classical in
/-- Shift the residue of the second factor if it is high, else of the first if that is. -/
private noncomputable def shiftPair {M : F[X]} (hM : M.Monic) (u : F[X]) (v : Duo F) : Duo F :=
  if h₂ : M.natDegree ≤ v.2.val.natDegree then
    (v.1, ⟨shiftRes M u v.2.val, (shiftRes_monic hM u v.2.property h₂).1⟩)
  else if h₁ : M.natDegree ≤ v.1.val.natDegree then
    (⟨shiftRes M u v.1.val, (shiftRes_monic hM u v.1.property h₁).1⟩, v.2)
  else v

private theorem shiftPair_spec {M : F[X]} (hM : M.Monic) (u : F[X]) {v : Duo F}
    (hv : high M v) :
    deg2 (shiftPair hM u v) = deg2 v ∧ high M (shiftPair hM u v) ∧
      M ∣ prod2 (shiftPair hM u v) - u * prod2 v := by
  unfold shiftPair
  split_ifs with h₂ h₁
  · obtain ⟨-, hdeg⟩ := shiftRes_monic hM u v.2.property h₂
    refine ⟨by simp only [deg2, hdeg], Or.inr (by simpa only [hdeg] using h₂), ?_⟩
    have := (shiftRes_dvd M u v.2.val).mul_left v.1.val
    simp only [prod2]
    convert this using 1
    ring
  · obtain ⟨-, hdeg⟩ := shiftRes_monic hM u v.1.property h₁
    refine ⟨by simp only [deg2, hdeg], Or.inl (by simpa only [hdeg] using h₁), ?_⟩
    have := (shiftRes_dvd M u v.1.val).mul_right v.2.val
    simp only [prod2]
    convert this using 1
    ring
  · exact absurd hv (by simp only [high]; omega)

private theorem shiftPair_injOn {M u : F[X]} (hM : M.Monic) (hu : IsCoprime u M) {v w : Duo F}
    (hv : high M v) (hw : high M w) (h : shiftPair hM u v = shiftPair hM u w) : v = w := by
  have hv' : M.natDegree ≤ v.2.val.natDegree ∨
      (¬ M.natDegree ≤ v.2.val.natDegree ∧ M.natDegree ≤ v.1.val.natDegree) := by
    unfold high at hv
    tauto
  have hw' : M.natDegree ≤ w.2.val.natDegree ∨
      (¬ M.natDegree ≤ w.2.val.natDegree ∧ M.natDegree ≤ w.1.val.natDegree) := by
    unfold high at hw
    tauto
  rcases hv' with hv₂ | ⟨hv₂, hv₁⟩ <;> rcases hw' with hw₂ | ⟨hw₂, hw₁⟩
  · simp only [shiftPair, dite_eq_left hv₂, dite_eq_left hw₂, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext (shiftRes_inj hM hu h.2))
  · simp only [shiftPair, dite_eq_left hv₂, dite_eq_right hw₂, dite_eq_left hw₁,
      Prod.mk.injEq] at h
    have : M.natDegree ≤ w.2.val.natDegree := by
      rw [← h.2, (shiftRes_monic hM u v.2.property hv₂).2]
      exact hv₂
    exact absurd this hw₂
  · simp only [shiftPair, dite_eq_right hv₂, dite_eq_left hv₁, dite_eq_left hw₂,
      Prod.mk.injEq] at h
    have : M.natDegree ≤ v.2.val.natDegree := by
      rw [h.2, (shiftRes_monic hM u w.2.property hw₂).2]
      exact hw₂
    exact absurd this hv₂
  · simp only [shiftPair, dite_eq_right hv₂, dite_eq_left hv₁, dite_eq_right hw₂,
      dite_eq_left hw₁, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (Subtype.ext (shiftRes_inj hM hu h.1)) h.2

open Classical in
/-- The high pairs of total degree at most `n` in two reduced classes are equinumerous. -/
private theorem card_high_le [Finite F] {m b b' : F[X]} (hm : m ≠ 0) (hb : IsCoprime b m)
    (hb' : IsCoprime b' m) (n : ℤ) :
    ((box n).filter fun v => high (normalize m) v ∧ m ∣ prod2 v - b).card ≤
      ((box n).filter fun v => high (normalize m) v ∧ m ∣ prod2 v - b').card := by
  have hM := monic_normalize hm
  obtain ⟨w, z, hwz⟩ := hb
  have hu : IsCoprime (b' * w) (normalize m) :=
    (hb'.mul_left ⟨b, z, by linear_combination hwz⟩).of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr dvd_rfl)
  refine Finset.card_le_card_of_injOn (shiftPair hM (b' * w)) (fun v hv => ?_)
    fun v hv v' hv' h => shiftPair_injOn hM hu (Finset.mem_filter.mp hv).2.1
      (Finset.mem_filter.mp hv').2.1 h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_box] at hv ⊢
  obtain ⟨hdeg, hhigh, hcls⟩ := hv
  obtain ⟨h₁, h₂, h₃⟩ := shiftPair_spec hM (b' * w) hhigh
  refine ⟨h₁ ▸ hdeg, h₂, ?_⟩
  have h₃' : m ∣ prod2 (shiftPair hM (b' * w) v) - b' * w * prod2 v :=
    normalize_dvd_iff.mp h₃
  have e : prod2 (shiftPair hM (b' * w) v) - b' =
      (prod2 (shiftPair hM (b' * w) v) - b' * w * prod2 v) + b' * w * (prod2 v - b) +
        m * (-(b' * z)) := by
    linear_combination b' * hwz
  rw [e]
  exact dvd_add (dvd_add h₃' (hcls.mul_left _)) (dvd_mul_right m _)

open Classical in
/-- The pairs in one reduced class are, up to a bounded number, a `1 / φ(m)` share of the pairs
coprime to `m`. -/
private theorem equidist [Fintype F] (κ : F[X] → ℕ) {m : F[X]} (hm : m ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : F[X], IsCoprime b m → ∀ n : ℤ,
      |cnt κ ∅ n (fun f => m ∣ f - b) -
          cnt (fun _ => 1) (divs m) n (fun _ => True) / totient m| ≤ K := by
  have hM := monic_normalize hm
  set M := normalize m
  set d := m.natDegree
  have hMd : M.natDegree = d := natDegree_normalize
  -- The low pairs: both factors of degree below `deg m`.
  set K₀ : ℕ := ((box (F := F) (2 * d : ℕ)).filter fun v => ¬ high M v).card
  refine ⟨K₀, Nat.cast_nonneg _, fun b hb n => ?_⟩
  -- Counts in a class split into high and low pairs.
  have hC (r : F[X]) : cnt κ ∅ n (fun f => m ∣ f - r) =
      ((box n).filter fun v => high M v ∧ m ∣ prod2 v - r).card +
        ((box n).filter fun v => ¬ high M v ∧ m ∣ prod2 v - r).card := by
    have hav : ((box n).filter fun v => avoids κ ∅ (prod2 v) ∧ m ∣ prod2 v - r) =
        (box n).filter fun v => m ∣ prod2 v - r :=
      Finset.filter_congr fun v _ => by simp [avoids]
    have hswap (A B : Duo F → Prop) [DecidablePred A] [DecidablePred B] :
        ((box n).filter A).filter B = (box n).filter fun v => B v ∧ A v := by
      ext v
      simp only [Finset.mem_filter]
      tauto
    rw [cnt, hav, ← Nat.cast_add, ← Finset.card_filter_add_card_filter_not
      (s := (box n).filter fun v => m ∣ prod2 v - r) (high M), hswap, hswap]
  have hlow (r : F[X]) :
      ((box n).filter fun v => ¬ high M v ∧ m ∣ prod2 v - r).card ≤ K₀ := by
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter, mem_box, high, not_or, not_le] at hv ⊢
    refine ⟨?_, hv.2.1⟩
    simp only [deg2]
    rw [hMd] at hv
    omega
  have hpair (r : F[X]) (hr : IsCoprime r m) :
      |cnt κ ∅ n (fun f => m ∣ f - b) - cnt κ ∅ n (fun f => m ∣ f - r)| ≤ K₀ := by
    rw [hC, hC, le_antisymm (card_high_le hm hb hr n) (card_high_le hm hr hb n)]
    have h₁ := hlow b
    have h₂ := hlow r
    rw [abs_le]
    constructor <;>
      · linarith [Nat.cast_le (α := ℝ) |>.mpr h₁, Nat.cast_le (α := ℝ) |>.mpr h₂,
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((box n).filter fun v => ¬ high M v ∧
            m ∣ prod2 v - b).card), (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((box n).filter
            fun v => ¬ high M v ∧ m ∣ prod2 v - r).card)]
  -- The reduced residues.
  set Res := (finite_degreeLT (F := F) d).toFinset.filter fun r => IsCoprime r m
  have hmemRes (r : F[X]) : r ∈ Res ↔ r.degree < (d : WithBot ℕ) ∧ IsCoprime r m := by
    simp only [Res, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hφ : totient m = Res.card := by
    rw [totient, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    rw [degree_eq_natDegree hm, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hres (f r : F[X]) (hr : r ∈ Res) : m ∣ f - r ↔ f %ₘ M = r := by
    have hrd : r.degree < M.degree := by
      rw [degree_eq_natDegree hM.ne_zero, hMd]
      exact ((hmemRes r).mp hr).1
    rw [← normalize_dvd_iff]
    constructor
    · intro h
      exact (modByMonic_eq_of_dvd_sub hM h).trans ((modByMonic_eq_self_iff hM).mpr hrd)
    · intro h
      have := modByMonic_add_div f M
      exact ⟨f /ₘ M, by rw [← h]; linear_combination -this⟩
  -- The pairs coprime to `m`, sorted by the residue of their product.
  have hQ : cnt (fun _ => 1) (divs m) n (fun _ => True) =
      ∑ r ∈ Res, cnt κ ∅ n (fun f => m ∣ f - r) := by
    have hcop (f : F[X]) : avoids (fun _ => 1) (divs m) f ↔ IsCoprime f m := by
      rw [coprime_iff_avoid hm]
      simp only [avoids, pow_one]
    rw [cnt]
    simp only [hcop, and_true]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => prod2 v %ₘ M) (t := Res)
      (s := (box n).filter fun v => IsCoprime (prod2 v) m) fun v hv => ?_]
    · push_cast
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [cnt]
      congr 2
      ext v
      simp only [Finset.mem_filter]
      rw [← hres _ r hr]
      constructor
      · rintro ⟨⟨h₁, -⟩, h₃⟩
        exact ⟨h₁, fun P hP => absurd hP (Finset.notMem_empty P), h₃⟩
      · rintro ⟨h₁, -, h₃⟩
        refine ⟨⟨h₁, ?_⟩, h₃⟩
        obtain ⟨c, hc⟩ := h₃
        have e : prod2 v = r + m * c := by linear_combination hc
        rw [e]
        exact ((hmemRes r).mp hr).2.add_mul_left_left c
    · have hv' := (Finset.mem_filter.mp hv).2
      change prod2 v %ₘ M ∈ (Res : Set F[X])
      rw [Finset.mem_coe, hmemRes]
      refine ⟨?_, ?_⟩
      · have := degree_modByMonic_lt (prod2 v) hM
        rwa [degree_eq_natDegree hM.ne_zero, hMd] at this
      · obtain ⟨c, hc⟩ : m ∣ prod2 v %ₘ M - prod2 v := by
          rw [← normalize_dvd_iff]
          have := modByMonic_add_div (prod2 v) M
          exact ⟨-(prod2 v /ₘ M), by linear_combination this⟩
        have e : prod2 v %ₘ M = prod2 v + m * c := by linear_combination hc
        rw [e]
        exact hv'.add_mul_left_left c
  -- Average the pairwise comparison over the reduced residues.
  have hcard : (0 : ℝ) < Res.card := by
    rw [← hφ]
    exact totient_pos hm
  rw [hQ, hφ, show cnt κ ∅ n (fun f => m ∣ f - b) -
      (∑ r ∈ Res, cnt κ ∅ n (fun f => m ∣ f - r)) / Res.card =
      (∑ r ∈ Res, (cnt κ ∅ n (fun f => m ∣ f - b) - cnt κ ∅ n (fun f => m ∣ f - r))) /
        Res.card by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp]
  rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |∑ r ∈ Res, (cnt κ ∅ n (fun f => m ∣ f - b) - cnt κ ∅ n (fun f => m ∣ f - r))|
      ≤ ∑ r ∈ Res, |cnt κ ∅ n (fun f => m ∣ f - b) - cnt κ ∅ n (fun f => m ∣ f - r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Res, (K₀ : ℝ) :=
        Finset.sum_le_sum fun r hr => hpair r ((hmemRes r).mp hr).2
    _ = K₀ * Res.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Primes away from the modulus -/

private abbrev Away (m : F[X]) := {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m}

private def toIrr {m : F[X]} : Away m ↪ Irr F :=
  ⟨fun P => ⟨P.val, P.property.1, P.property.2.1⟩, fun _ _ h =>
    Subtype.ext (by simpa using congrArg Subtype.val h)⟩

private theorem toIrr_val {m : F[X]} (P : Away m) : (toIrr P).val = P.val := rfl

/-- Multiplying by a power of a prime away from `m` moves a reduced class to a reduced class. -/
private theorem class_shift {m b : F[X]} (hb : IsCoprime b m) (P : Away m) (k : ℕ) :
    ∃ b' : F[X], IsCoprime b' m ∧ (fun f => m ∣ P.val ^ k * f - b) = fun f => m ∣ f - b' := by
  have hc : IsCoprime (P.val ^ k) m :=
    ((P.property.2.1.isCoprime_or_dvd m).resolve_right P.property.2.2).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have hu : IsCoprime u m := ⟨P.val ^ k, v, by linear_combination huv⟩
  refine ⟨u * b, hu.mul_left hb, funext fun f => propext ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [show f - u * b = u * (P.val ^ k * f - b) + m * (v * f) by linear_combination (-f) * huv]
    exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_right m _)
  · rw [show P.val ^ k * f - b = P.val ^ k * (f - u * b) + m * (-(b * v)) by
      linear_combination b * huv]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right m _)

/-- Ordered factorisations into two monic factors are pairs of monic polynomials. -/
private def splitTwo (f : F[X]) :
    {v : Duo F // prod2 v = f} ≃ {w : Fin 2 → F[X] // (∀ i, (w i).Monic) ∧ ∏ i, w i = f} where
  toFun v := ⟨![v.1.1.val, v.1.2.val], fun i => by
      fin_cases i
      · exact v.1.1.property
      · exact v.1.2.property, by simpa [Fin.prod_univ_two, prod2] using v.2⟩
  invFun w := ⟨(⟨w.1 0, w.2.1 0⟩, ⟨w.1 1, w.2.1 1⟩), by
    simpa [Fin.prod_univ_two, prod2] using w.2.2⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (funext fun i => by fin_cases i <;> rfl)

private theorem deg2_eq (v : Duo F) : deg2 v = (prod2 v).natDegree :=
  (natDegree_mul v.1.property.ne_zero v.2.property.ne_zero).symm

private theorem prod2_monic (v : Duo F) : (prod2 v).Monic := v.1.property.mul v.2.property

/-- Once every small prime away from `m` is sieved, the count is the progression sum. -/
private theorem cnt_eventually [Finite F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a m : F[X]} (ham : IsCoprime a m)
    (N : ℕ) :
    ∀ᶠ t : Finset (Away m) in atTop,
      cnt κ (t.map toIrr) N (fun f => m ∣ f - a) = bFreeDivisorSumMod κ 2 N a m := by
  classical
  have hT : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a}.Finite :=
    (finite_monics N).subset fun f hf => ⟨hf.1, hf.2.1⟩
  have hA : {P : Away m | P.val.natDegree ≤ N}.Finite :=
    ((finite_monics (F := F) N).preimage (f := fun P : Away m => P.val)
      Subtype.val_injective.injOn).subset fun P hP => ⟨P.property.1, hP⟩
  filter_upwards [eventually_ge_atTop hA.toFinset] with t ht
  have hiff (v : Duo F) (hv : v ∈ box N) :
      (avoids κ (t.map toIrr) (prod2 v) ∧ m ∣ prod2 v - a) ↔ prod2 v ∈ hT.toFinset := by
    have hdeg : (prod2 v).natDegree ≤ N := by
      have := mem_box.mp hv
      rw [← deg2_eq]
      omega
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hav, hma⟩ => ⟨prod2_monic v, hdeg, fun P hPm hP hPf => ?_, hma⟩,
      fun ⟨_, _, hfree, hma⟩ => ⟨fun Q _ => hfree Q.val Q.property.1 Q.property.2, hma⟩⟩
    have hPd : P ∣ prod2 v := (dvd_pow_self P (by have := hκ P hPm hP; omega)).trans hPf
    by_cases hPm' : P ∣ m
    · have hPa : P ∣ a := by simpa using dvd_sub hPd (hPm'.trans hma)
      exact hP.not_isUnit (ham.isUnit_of_dvd' hPa hPm')
    · have hmem : (⟨P, hPm, hP, hPm'⟩ : Away m) ∈ t := ht (by
        rw [Set.Finite.mem_toFinset]
        exact (natDegree_le_of_dvd hPd (prod2_monic v).ne_zero).trans hdeg)
      exact hav ⟨P, hPm, hP⟩ (Finset.mem_map_of_mem toIrr hmem) hPf
  rw [bFreeDivisorSumMod, finsum_mem_eq_finite_toFinset_sum _ hT, cnt, Finset.filter_congr hiff,
    Finset.card_eq_sum_card_fiberwise (f := prod2) (t := hT.toFinset)
      (s := (box (N : ℤ)).filter fun v => prod2 v ∈ hT.toFinset)
      fun v hv => (Finset.mem_filter.mp hv).2]
  push_cast
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := (Set.Finite.mem_toFinset _).mp hf
  rw [monicDivisorCount, ← Nat.card_congr (splitTwo f), ← Nat.card_eq_finsetCard]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  simp only [Finset.mem_filter, mem_box]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨⟨?_, h ▸ hf⟩, h⟩
    rw [deg2_eq, h]
    exact_mod_cast hf'.2.1

/-! ### Local estimates -/

private theorem local_bounds {q s : ℝ} (hq : 2 ≤ q) (hs : 0 < s) (hs₁ : s ≤ 1) {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    maj q s k d ≤ 2 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * q ^ (-(s * (k * d : ℕ))) ∧
      |fac q k d - 1| ≤ 2 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * q ^ (-(s * (k * d : ℕ))) ∧
      |mom q k d| ≤ 4 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * q ^ (-(s * (k * d : ℕ))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set x := (q ^ d)⁻¹ with hx
  set w := q ^ (-(s * (k * d : ℕ))) with hw
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
  have hxk : x ^ k ≤ w := by
    rw [hx, inv_pow, ← pow_mul, mul_comm, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    nlinarith [Nat.cast_nonneg (α := ℝ) (k * d)]
  have hxk1 : x ^ (k + 1) ≤ x ^ k := pow_le_pow_of_le_one hx0 hx1 (Nat.le_succ k)
  have hww : q ^ (-(s * ((k + 1) * d : ℕ))) ≤ w := by
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have : ((k * d : ℕ) : ℝ) ≤ ((k + 1) * d : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right d (Nat.le_succ k)
    nlinarith
  have hkd : (k : ℝ) ≤ (k * d : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right k hd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : 2 * (k : ℝ) + 1 ≤ 2 * (((k * d : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
  have hw0 : 0 ≤ w := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hxk0 : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hxk10 : 0 ≤ x ^ (k + 1) := pow_nonneg hx0 (k + 1)
  refine ⟨?_, ?_, ?_⟩
  · unfold maj
    rw [← hw]
    calc (k + 1 : ℝ) * w + k * q ^ (-(s * ((k + 1) * d : ℕ))) ≤ (k + 1) * w + k * w :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hww hk0)
      _ ≤ 2 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * w := by nlinarith
  · unfold fac
    rw [← hx]
    have hle : 0 ≤ (k + 1 : ℝ) * x ^ k - k * x ^ (k + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hxk1 hk0]
    rw [show 1 - (k + 1 : ℝ) * x ^ k + k * x ^ (k + 1) - 1 =
      -((k + 1 : ℝ) * x ^ k - k * x ^ (k + 1)) by ring, abs_neg, abs_of_nonneg hle]
    calc (k + 1 : ℝ) * x ^ k - k * x ^ (k + 1) ≤ (k + 1) * x ^ k := by
          nlinarith [mul_nonneg hk0 hxk10]
      _ ≤ (k + 1) * w := mul_le_mul_of_nonneg_left hxk (by positivity)
      _ ≤ 2 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * w := mul_le_mul_of_nonneg_right (by linarith) hw0
  · have hf := fac_pos hq hk hd
    have hdiff0 : 0 ≤ x ^ k - x ^ (k + 1) := sub_nonneg.mpr hxk1
    have hnum : 0 ≤ (k : ℝ) * (k + 1) * d * (x ^ k - x ^ (k + 1)) := by positivity
    unfold mom
    rw [← hx, abs_div, abs_of_nonneg hnum, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    have hkd' : (k : ℝ) * (k + 1) * d ≤ (((k * d : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ k * k)]
    have hdiff : x ^ k - x ^ (k + 1) ≤ w := by linarith
    have hW : 0 ≤ (((k * d : ℕ) : ℝ) + 1) ^ 2 * w := by positivity
    calc (k : ℝ) * (k + 1) * d * (x ^ k - x ^ (k + 1))
        ≤ (((k * d : ℕ) : ℝ) + 1) ^ 2 * w :=
          mul_le_mul hkd' hdiff hdiff0 (by positivity)
      _ ≤ 4 * (((k * d : ℕ) : ℝ) + 1) ^ 2 * w * fac q k d := by nlinarith

private theorem summable_local [Fintype F] (κ : F[X] → ℕ) (m : F[X]) {s : ℝ} (hs : 0 < s)
    (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable fun P : Away m =>
      (((κ P * P.val.natDegree : ℕ) : ℝ) + 1) ^ 2 *
        (Fintype.card F : ℝ) ^ (-(s * (κ P * P.val.natDegree : ℕ))) := by
  simpa only [neg_mul, Function.comp_def, toIrr_val] using
    (summable_monicPrime_kappaDegree κ hs hsk).comp_injective (toIrr (m := m)).injective

private theorem fac_mom_eq [Fintype F] (κ : F[X] → ℕ) (P : F[X]) (hP : P.Monic)
    (hk : 0 < κ P) (hd : 0 < P.natDegree) :
    fac (Fintype.card F) (κ P) P.natDegree =
        1 - (κ P + 1 : ℝ) / fqNorm P ^ κ P + (κ P : ℝ) / fqNorm P ^ (κ P + 1) ∧
      mom (Fintype.card F) (κ P) P.natDegree =
        (κ P : ℝ) * (κ P + 1) * P.natDegree * (fqNorm P - 1) /
          (fqNorm P ^ (κ P + 1) - fqNorm P * (κ P + 1) + κ P) := by
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hN : fqNorm P = (Fintype.card F : ℝ) ^ P.natDegree := by simp [fqNorm, hP.ne_zero]
  have hf := fac_pos hq2 hk hd
  have hN0 : 0 < fqNorm P := by rw [hN]; positivity
  have hfac : fac (Fintype.card F) (κ P) P.natDegree =
      1 - (κ P + 1 : ℝ) / fqNorm P ^ κ P + (κ P : ℝ) / fqNorm P ^ (κ P + 1) := by
    rw [fac, ← hN, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
  refine ⟨hfac, ?_⟩
  have hden : fqNorm P ^ (κ P + 1) - fqNorm P * (κ P + 1) + κ P =
      fqNorm P ^ (κ P + 1) * fac (Fintype.card F) (κ P) P.natDegree := by
    rw [hfac]
    field_simp
    ring
  rw [hden, mom, ← hN, inv_pow, inv_pow]
  field_simp
  ring

/-! ### Assembly -/

/-- The asymptotic at an exponent `s` between `1 / κ_min` and `1`, with the main term written
through the local factors. -/
private theorem asymptotic_at [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a m : F[X]} (hm : m ≠ 0)
    (ham : IsCoprime a m) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    (fun N : ℕ => (bFreeDivisorSumMod κ 2 N a m : ℝ) -
        (∏ P ∈ divs m, fac (Fintype.card F) 1 P.val.natDegree) / totient m *
          ((Fintype.card F : ℝ) ^ N / (1 - 1 / (Fintype.card F : ℝ))) *
          (∏' P : Away m, fac (Fintype.card F) (κ P) P.val.natDegree) *
          ((N : ℝ) + 1 - 1 / ((Fintype.card F : ℝ) - 1) +
            ∑ P ∈ divs m, mom (Fintype.card F) 1 P.val.natDegree +
            ∑' P : Away m, mom (Fintype.card F) (κ P) P.val.natDegree))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ (s * N) := by
  classical
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  have hφ := totient_pos (F := F) hm
  set q : ℝ := (Fintype.card F : ℝ) with hq
  set c : ℝ := (∏ P ∈ divs m, fac q 1 P.val.natDegree) / totient m with hc
  set L : ℝ := ∑ P ∈ divs m, mom q 1 P.val.natDegree with hL
  -- The pairs coprime to the modulus.
  obtain ⟨K₁, hK₁, hb₁⟩ := base_all (F := F) (fun _ => 1) hs hs₁
  have hD (n : ℤ) := err_bound (fun _ => 1) (fun _ => True) (fun _ _ => one_pos)
    (fun R => R = fun _ => True) (by rintro P - R rfl k; rfl)
    (by rintro R rfl n; exact hb₁ n) (divs m) (fun _ _ => trivial) _ rfl n
  set W₁ : ℝ := ∏ P ∈ divs m, (1 + maj q s 1 P.val.natDegree) with hW₁
  have hhW₁0 : 0 ≤ W₁ := Finset.prod_nonneg fun P _ => by unfold maj; positivity
  obtain ⟨K₀, hK₀, he⟩ := equidist κ hm
  set K₂ : ℝ := K₀ + K₁ * W₁ / totient m with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  -- The base case for a reduced class.
  have hbase (R : F[X] → Prop) (hR : ∃ b, IsCoprime b m ∧ R = fun f => m ∣ f - b) (n : ℤ) :
      |cnt κ ∅ n R - mt q c L κ ∅ n| ≤ K₂ * q ^ (s * n) := by
    obtain ⟨b, hb, rfl⟩ := hR
    have hmt : mt q c L κ ∅ n = mt q 1 0 (fun _ => 1) (divs m) n / totient m := by
      simp only [mt, eul, cor, Finset.prod_empty, Finset.sum_empty, hc, hL]
      ring
    have h₁ : |cnt κ ∅ n (fun f => m ∣ f - b) -
        cnt (fun _ => 1) (divs m) n (fun _ => True) / totient m| ≤ K₀ * q ^ (s * n) := by
      rcases lt_or_ge n 0 with hn | hn
      · rw [cnt_of_neg _ _ hn, cnt_of_neg _ _ hn]
        simp only [zero_div, sub_zero, abs_zero]
        positivity
      · exact (he b hb n).trans (le_mul_of_one_le_right hK₀
          (Real.one_le_rpow (by linarith) (by positivity)))
    have h₂ : |cnt (fun _ => 1) (divs m) n (fun _ => True) / totient m -
        mt q 1 0 (fun _ => 1) (divs m) n / totient m| ≤ K₁ * W₁ / totient m * q ^ (s * n) := by
      rw [← sub_div, abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
      calc _ ≤ K₁ * q ^ (s * n) * W₁ := hD n
        _ = _ := by field_simp
    rw [hmt]
    calc _ ≤ _ := abs_sub_le _ (cnt (fun _ => 1) (divs m) n (fun _ => True) / totient m) _
      _ ≤ K₀ * q ^ (s * n) + K₁ * W₁ / totient m * q ^ (s * n) := add_le_add h₁ h₂
      _ = _ := by ring
  -- Sieving the primes away from the modulus.
  have hC (t : Finset (Away m)) (n : ℤ) :=
    err_bound κ (fun P => ¬ P.val ∣ m)
      (fun P _ => by have := hκ P.val P.property.1 P.property.2; omega)
      (fun R => ∃ b, IsCoprime b m ∧ R = fun f => m ∣ f - b)
      (by
        rintro P hP R ⟨b, hb, rfl⟩ k
        exact class_shift hb ⟨P.val, P.property.1, P.property.2, hP⟩ k)
      hbase (t.map toIrr)
      (by
        intro P hP
        obtain ⟨Q, -, rfl⟩ := Finset.mem_map.mp hP
        exact Q.property.2.2)
      _ ⟨a, ham, rfl⟩ n
  -- Summability of the local data.
  have hk (P : Away m) : 0 < κ P.val := by
    have := hκ P.val P.property.1 P.property.2.1
    omega
  have hloc (P : Away m) := local_bounds hq2 hs hs₁.le (hk P) P.property.2.1.natDegree_pos
  have hsum := summable_local κ m hs hsk
  have hmaj : Summable fun P : Away m => maj q s (κ P) P.val.natDegree :=
    (hsum.mul_left 2).of_nonneg_of_le (fun P => by unfold maj; positivity)
      (fun P => (hloc P).1.trans_eq (mul_assoc _ _ _))
  have hfacM : Multipliable fun P : Away m => fac q (κ P) P.val.natDegree := by
    have h : Summable fun P : Away m => ‖fac q (κ P) P.val.natDegree - 1‖ :=
      (hsum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun P => (hloc P).2.1.trans_eq (mul_assoc _ _ _))
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable h
  have hmomS : Summable fun P : Away m => mom q (κ P) P.val.natDegree :=
    Summable.of_norm ((hsum.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun P => (hloc P).2.2.trans_eq (mul_assoc _ _ _)))
  have hmajM : Multipliable fun P : Away m => 1 + maj q s (κ P) P.val.natDegree :=
    multipliable_one_add_of_summable (hmaj.congr fun P =>
      (Real.norm_of_nonneg (by unfold maj; positivity)).symm)
  -- The limit over the sieved primes.
  apply IsBigO.of_bound (K₂ * ∏' P : Away m, (1 + maj q s (κ P) P.val.natDegree))
  filter_upwards with N
  have hlim₁ : Tendsto (fun t : Finset (Away m) => cnt κ (t.map toIrr) N (fun f => m ∣ f - a))
      atTop (nhds (bFreeDivisorSumMod κ 2 N a m : ℝ)) :=
    tendsto_const_nhds.congr' ((cnt_eventually κ hκ ham N).mono fun _ h => h.symm)
  have hlim₂ : Tendsto (fun t : Finset (Away m) => mt q c L κ (t.map toIrr) N) atTop
      (nhds (c * (q ^ N / (1 - 1 / q)) * (∏' P : Away m, fac q (κ P) P.val.natDegree) *
        ((N : ℝ) + 1 - 1 / (q - 1) + L + ∑' P : Away m, mom q (κ P) P.val.natDegree))) := by
    simp only [mt, eul, cor, Finset.prod_map, Finset.sum_map, toIrr_val, zpow_natCast,
      Int.cast_natCast]
    exact (tendsto_const_nhds.mul
      (by simpa only [HasProd, SummationFilter.unconditional_filter] using hfacM.hasProd)).mul
      (tendsto_const_nhds.add
        (by simpa only [HasSum, SummationFilter.unconditional_filter] using hmomS.hasSum))
  have hlim₃ : Tendsto (fun t : Finset (Away m) => K₂ * q ^ (s * ((N : ℤ) : ℝ)) *
      ∏ P ∈ t.map toIrr, (1 + maj q s (κ P) P.val.natDegree)) atTop
      (nhds (K₂ * q ^ (s * ((N : ℤ) : ℝ)) *
        ∏' P : Away m, (1 + maj q s (κ P) P.val.natDegree))) := by
    simp only [Finset.prod_map, toIrr_val]
    exact tendsto_const_nhds.mul
      (by simpa only [HasProd, SummationFilter.unconditional_filter] using hmajM.hasProd)
  have hle := le_of_tendsto_of_tendsto (hlim₁.sub hlim₂).abs hlim₃
    (Eventually.of_forall fun t => hC t N)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
  refine hle.trans_eq ?_
  push_cast
  ring

/-- The constants of the modulus in the form of the statement. -/
private theorem modulus_constants [Fintype F] {m : F[X]} (hm : m ≠ 0) :
    (∏ P ∈ divs m, fac (Fintype.card F) 1 P.val.natDegree) / totient m =
        (∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)) / fqNorm m ∧
      ∑ P ∈ divs m, mom (Fintype.card F) 1 P.val.natDegree =
        2 * ∑ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m},
          (P.natDegree : ℝ) / (fqNorm P - 1) := by
  rw [finprod_divs hm, finsum_divs hm, Finset.mul_sum]
  have hfac (P : Irr F) : fac (Fintype.card F) 1 P.val.natDegree = (1 - 1 / fqNorm P.val) ^ 2 := by
    rw [fac, fqNorm_irr]
    push_cast
    ring
  have hmom (P : Irr F) : mom (Fintype.card F) 1 P.val.natDegree =
      2 * ((P.val.natDegree : ℝ) / (fqNorm P.val - 1)) := by
    have h1 := one_lt_fqNorm P
    rw [mom, hfac, fqNorm_irr] at *
    have h0 : (Fintype.card F : ℝ) ^ P.val.natDegree - 1 ≠ 0 := by linarith
    have h0' : (Fintype.card F : ℝ) ^ P.val.natDegree ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨?_, Finset.sum_congr rfl fun P _ => hmom P⟩
  have hA : ∏ P ∈ divs m, (1 - 1 / fqNorm P.val) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ => by
    have := one_lt_fqNorm P
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr this)).ne'
  have hm0 : fqNorm m ≠ 0 := by simp [fqNorm, hm]
  simp only [hfac, Finset.prod_pow]
  rw [totient_eq hm, finprod_divs hm]
  field_simp

end bFreeDivisorSumMod_two_isBigO

open bFreeDivisorSumMod_two_isBigO in
/-- **Asymptotic for the B-free divisor function in an arithmetic progression.** Let $F$ be a
finite field with $q$ elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let
$\kappa$ assign a natural number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every
monic irreducible $P$; let $\kappa_{\min}$ be the minimum of $\kappa(P)$ over the monic
irreducible $P$. Let $m \ne 0$ and $a$ be polynomials in $F[T]$ with $a$ coprime to $m$, and let
$\tilde D_{\kappa,2}(N, a, m)$ be the sum of $d_2(f)$ over the monic $B_\kappa$-free $f$ of degree
at most $N$ with $f \equiv a \pmod m$, where $d_2(f)$ is the number of pairs of monic polynomials
with product $f$, and $f$ is $B_\kappa$-free when no $P^{\kappa(P)}$ with $P$ monic irreducible
divides it. Writing $\kappa$ for $\kappa(P)$ inside sums and products over $P$, put
$$
M(N) = \frac{q^N}{(1 - 1/q) \, |m|} \prod_{P \mid m} \Bigl(1 - \frac{1}{|P|}\Bigr)
\prod_{P \nmid m} \Bigl(1 - \frac{\kappa + 1}{|P|^{\kappa}} + \frac{\kappa}{|P|^{\kappa + 1}}\Bigr)
\times \Bigl(N + 1 - \frac{1}{q - 1} + 2 \sum_{P \mid m} \frac{\deg P}{|P| - 1} +
\sum_{P \nmid m}
\frac{\kappa (\kappa + 1) \deg P \, (|P| - 1)}{|P|^{\kappa + 1} - |P| (\kappa + 1) + \kappa}\Bigr),
$$
where $P$ runs over the monic irreducible polynomials dividing, respectively not dividing, $m$.
Then for every $\varepsilon > 0$,
$\tilde D_{\kappa,2}(N, a, m) - M(N) = O\bigl(q^{(1/\kappa_{\min} + \varepsilon) N}\bigr)$ as
$N \to \infty$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 3, second formula
(`integers-2026-A80-thm-3`); `Φ` as defined after Theorem 3. -/
public theorem bFreeDivisorSumMod_two_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a m : F[X]}
    (hm : m ≠ 0) (ham : IsCoprime a m) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (bFreeDivisorSumMod κ 2 N a m : ℝ) -
        (Fintype.card F : ℝ) ^ N *
            (∏ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m}, (1 - 1 / fqNorm P)) /
            ((1 - 1 / (Fintype.card F : ℝ)) * fqNorm m) *
          (∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
              (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
          ((N : ℝ) + 1 - 1 / ((Fintype.card F : ℝ) - 1) +
            2 * (∑ᶠ P ∈ {P : F[X] | P.Monic ∧ Irreducible P ∧ P ∣ m},
              (P.natDegree : ℝ) / (fqNorm P - 1)) +
            ∑' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
              (κ P : ℝ) * (κ P + 1) * (P : F[X]).natDegree * (fqNorm (P : F[X]) - 1) /
                (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P)))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N) := by
  have hk2 : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hk0 : (0 : ℝ) < kappaMin κ := by linarith
  have hka : 1 / (kappaMin κ : ℝ) * kappaMin κ = 1 := one_div_mul_cancel hk0.ne'
  have ha : 1 / (kappaMin κ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
  have hδ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hδ₁ := min_le_left ε (1 / 2)
  have hδ₂ := min_le_right ε (1 / 2)
  have hs0 : 0 < 1 / (kappaMin κ : ℝ) + min ε (1 / 2) / 2 := by positivity
  have hs1 : 1 / (kappaMin κ : ℝ) + min ε (1 / 2) / 2 < 1 := by linarith
  have hsk : 1 < (1 / (kappaMin κ : ℝ) + min ε (1 / 2) / 2) * kappaMin κ := by
    nlinarith [mul_pos hδ hk0]
  have h := asymptotic_at κ hκ hm ham hs0 hs1 hsk
  obtain ⟨hc₁, hc₂⟩ := modulus_constants (F := F) hm
  have hfac (P : Away m) := (fac_mom_eq κ P.val P.property.1
    (by have := hκ P.val P.property.1 P.property.2.1; omega)
    P.property.2.1.natDegree_pos).1
  have hmom (P : Away m) := (fac_mom_eq κ P.val P.property.1
    (by have := hκ P.val P.property.1 P.property.2.1; omega)
    P.property.2.1.natDegree_pos).2
  simp only [hc₁, hc₂, hfac, hmom] at h
  refine (h.congr_left fun N => by
    rw [div_mul_div_comm, mul_comm _ ((Fintype.card F : ℝ) ^ N), mul_comm (fqNorm m)]).trans
    (IsBigO.of_bound 1 ?_)
  filter_upwards with N
  have hq : 1 ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hq
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

end

end MetaMathlibExt
