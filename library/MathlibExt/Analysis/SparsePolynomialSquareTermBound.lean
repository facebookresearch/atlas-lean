/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination

/-!
# Term counts in squares of polynomials

Schinzel's theorem bounds the number of nonzero coefficients of a complex polynomial
in terms of the number of nonzero coefficients of its square.
-/

@[expose] public section

namespace MathlibExt.Analysis.SparsePolynomialSquareTermBoundWanted

/-- **Erdős–Rényi conjecture on squares of sparse polynomials.** There is a function
$f : \mathbb{N} \to \mathbb{N}$ such that for every integer $k \ge 1$, every complex polynomial $p$
with at least $f(k)$ nonzero coefficients has a square $p^2$ with at least $k$ nonzero
coefficients. -/
def conjecture : Prop :=
  ∃ f : ℕ → ℕ,
    ∀ k : ℕ, 0 < k →
      ∀ p : Polynomial ℂ,
        f k ≤ p.support.card → k ≤ (p ^ 2).support.card

open Polynomial
open scoped Pointwise

private abbrev P := Polynomial ℂ

private lemma mulSupp (p q : P) : (p * q).support ⊆ p.support + q.support := by
  intro i hi
  rw [mem_support_iff, coeff_mul] at hi
  obtain ⟨⟨a, b⟩, hab, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Finset.mem_add.mpr ⟨a, mem_support_iff.mpr (left_ne_zero_of_mul h),
    b, mem_support_iff.mpr (right_ne_zero_of_mul h), Finset.HasAntidiagonal.mem_antidiagonal.mp hab⟩

private lemma mulCard (p q : P) :
    (p * q).support.card ≤ p.support.card * q.support.card :=
  (Finset.card_le_card (mulSupp p q)).trans Finset.card_add_le

private lemma subCard (p q : P) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le p.support q.support)
  intro i hi
  contrapose hi
  simp only [Finset.mem_union, mem_support_iff, not_or, not_not] at hi
  simp [mem_support_iff, hi.1, hi.2]

private lemma sumSupp {ι : Type} {s : Finset ι} {f : ι → P} {t : Finset ℕ}
    (h : ∀ i ∈ s, (f i).support ⊆ t) : (∑ i ∈ s, f i).support ⊆ t := by
  intro j hj
  rw [mem_support_iff, finsetSum_coeff] at hj
  obtain ⟨i, hi, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact h i hi (mem_support_iff.mpr he)

-- A bounded list of exponents has only finitely many possible addition tables.
private lemma weights (k : ℕ) :
    ∃ b : ℕ, ∀ s : Finset ℕ, 0 ∈ s → s.card ≤ k →
      ∃ w : ℕ → ℕ, (∀ i ∈ s, w i ≤ b) ∧ (∀ i ∈ s, w i = 0 ↔ i = 0) ∧
        ∀ i ∈ s, ∀ j ∈ s, i + j ∈ s → w (i + j) = w i + w j := by
  classical
  let table (u : Fin k → ℕ) : Set (Fin k × Fin k × Fin k) × Set (Fin k) :=
    ({t | u t.1 + u t.2.1 = u t.2.2}, {i | u i = 0})
  choose rep hr using fun t : Set.range table ↦ t.property
  let f (t : Set.range table × Fin k) := rep t.1 t.2
  let b := Finset.univ.sup f
  have hb (x : Set.range table × Fin k) : f x ≤ b := Finset.le_sup (Finset.mem_univ x)
  refine ⟨b, fun s h0 hs ↦ ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := Fin k) (by simpa)
  let instLocalAuto1 : Nonempty ↥s := ⟨⟨0, h0⟩⟩
  let u (i : Fin k) : ℕ := (Function.invFun e i).val
  let t : Set.range table := ⟨table u, u, rfl⟩
  have he : table (rep t) = table u := hr t
  let w (i : ℕ) := if h : i ∈ s then rep t (e ⟨i, h⟩) else 0
  have hw (i : ℕ) (hi : i ∈ s) : w i = rep t (e ⟨i, hi⟩) := by simp [w, hi]
  have hu (i : ℕ) (hi : i ∈ s) : u (e ⟨i, hi⟩) = i := by
    simp [u, Function.leftInverse_invFun e.injective _]
  refine ⟨w, fun i hi ↦ (hw i hi).trans_le (hb (t, e ⟨i, hi⟩)), ?_, ?_⟩
  · intro i hi
    rw [hw i hi]
    change e ⟨i, hi⟩ ∈ (table (rep t)).2 ↔ _
    rw [he]
    exact (hu i hi).congr_left
  · intro i hi j hj hij
    rw [hw i hi, hw j hj, hw _ hij, eq_comm]
    change (e ⟨i, hi⟩, e ⟨j, hj⟩, e ⟨i + j, hij⟩) ∈ (table (rep t)).1
    rw [he]
    change u _ + u _ = u _
    rw [hu, hu, hu]

-- Attach a second exponent to each monomial, keeping its original exponent as well.
private noncomputable def tag (w : ℕ → ℕ) : P →+ Polynomial P where
  toFun p := p.sum fun i c ↦ monomial (w i) (monomial i c)
  map_zero' := by simp [sum_def]
  map_add' p q := sum_add_index p q _ (by simp) (by simp)

private lemma tagSum (w : ℕ → ℕ) (p : P) :
    tag w p = ∑ i ∈ p.support, monomial (w i) (monomial i (p.coeff i)) := rfl

private lemma tagEval (w : ℕ → ℕ) (p : P) : eval 1 (tag w p) = p := by
  rw [tagSum, eval_finsetSum]
  simpa [eval_monomial, sum_def] using p.sum_monomial_eq

private lemma tagCoeff (w : ℕ → ℕ) (p : P) (n : ℕ) :
    ((tag w p).coeff n).support ⊆ p.support := by
  rw [tagSum, finsetSum_coeff]
  apply sumSupp
  intro i hi
  by_cases h : i ∈ p.support ∧ w i = n
  · rw [← h.2, coeff_monomial_same]
    exact (support_monomial_subset _ _).trans (Finset.singleton_subset_iff.mpr hi)
  · have hn : w i ≠ n := fun he ↦ h ⟨hi, he⟩
    simp [coeff_monomial, hn]

private lemma tagZero (w : ℕ → ℕ) (p : P) (hp : p.coeff 0 ≠ 0)
    (hw : ∀ i ∈ p.support, w i = 0 ↔ i = 0) : (tag w p).coeff 0 = C (p.coeff 0) := by
  have h0 := mem_support_iff.mpr hp
  rw [tagSum, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 h0, (hw 0 h0).mpr rfl,
    coeff_monomial_same, monomial_zero_left]
  intro i hi h
  simp [coeff_monomial, mt (hw i hi).mp h]

private lemma tagMul (w : ℕ → ℕ) (p q : P)
    (hw : ∀ i ∈ p.support, ∀ j ∈ q.support, w (i + j) = w i + w j) :
    tag w (p * q) = tag w p * tag w q := by
  rw [tagSum w p, tagSum w q]
  conv_lhs =>
    rw [← p.sum_monomial_eq, ← q.sum_monomial_eq, sum_def, sum_def]
  rw [Finset.sum_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
  change (monomial (i + j) (p.coeff i * q.coeff j)).sum
    (fun n c ↦ monomial (w n) (monomial n c)) = _
  rw [sum_monomial_index _ _ (by simp), hw i hi j hj]

-- Bound all the original exponents occurring through degree n of the quotient.
private lemma quotientSupp (k n : ℕ) :
    ∃ b : ℕ, ∀ (w : ℕ → ℕ) (a g : P) (q : Polynomial P),
      a.support.card ≤ k → g.support.card ≤ k → a.coeff 0 ≠ 0 →
      (tag w a).coeff 0 = C (a.coeff 0) → tag w g = tag w a * q →
      ∃ s : Finset ℕ, s.card ≤ b ∧ ∀ i < n, (q.coeff i).support ⊆ s := by
  induction n with
  | zero =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ _ ↦ ⟨∅, le_rfl, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨k + k * b, fun w a g q ha hg h0 hc hq ↦ ?_⟩
    obtain ⟨s, hs, h⟩ := hb w a g q ha hg h0 hc hq
    refine ⟨g.support ∪ (a.support + s), (Finset.card_union_le _ _).trans
      (Nat.add_le_add hg (Finset.card_add_le.trans (Nat.mul_le_mul ha hs))), ?_⟩
    intro i hi j hj
    by_contra hj'
    rw [Finset.mem_union, not_or] at hj'
    have hz : ((tag w g).coeff i).coeff j = 0 := by
      by_contra hn
      exact hj'.1 (tagCoeff w g i (mem_support_iff.mpr hn))
    rw [hq, coeff_mul, finsetSum_coeff, Finset.sum_eq_single_of_mem (0, i)
      (by simp), hc, coeff_C_mul] at hz
    · exact mul_ne_zero h0 (mem_support_iff.mp hj) hz
    · rintro ⟨u, v⟩ huv hne
      have huv' : u + v = i := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have hv : v < n := by
        by_contra! hle
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      by_contra hn
      exact hj'.2 (Finset.add_subset_add (tagCoeff w a u) (h v hv)
        (mulSupp _ _ (mem_support_iff.mpr hn)))

private lemma sparseQuotient (k : ℕ) :
    ∃ b : ℕ, ∀ a p : P, a.coeff 0 ≠ 0 → a.support.card ≤ k →
      (a * p).support.card ≤ k → (p ^ 2).support.card ≤ k → p.support.card ≤ b := by
  obtain ⟨d, hd⟩ := weights ((k+k+k) + (k+k+k)*(k+k+k) + (k+k+k)*(k+k+k)*(k+k+k))
  obtain ⟨b, hb⟩ := quotientSupp k (d+1)
  refine ⟨b, fun a p h0 ha hg hf ↦ ?_⟩
  let g := a * p
  let f := p ^ 2
  let t := a.support ∪ g.support ∪ f.support
  have ht : t.card ≤ k+k+k := (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hg)) hf)
  let s := t ∪ (t+t) ∪ (t+t+t)
  have hts : t ⊆ s := (Finset.subset_union_left).trans Finset.subset_union_left
  have hat : a.support ⊆ t := Finset.subset_union_left.trans Finset.subset_union_left
  have hgt : g.support ⊆ t := Finset.subset_union_right.trans Finset.subset_union_left
  have hft : f.support ⊆ t := Finset.subset_union_right
  have htt := (Finset.card_add_le (s := t) (t := t)).trans (Nat.mul_le_mul ht ht)
  obtain ⟨w, hw, hz, hplus⟩ := hd s (hts (hat (mem_support_iff.mpr h0)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ht htt))
      (Finset.card_add_le.trans (Nat.mul_le_mul htt ht))))
  have hs (u : P) (hu : u.support ⊆ t) : tag w (u*u) = tag w u * tag w u :=
    tagMul _ _ _ fun i hi j hj ↦ hplus i (hts (hu hi)) j (hts (hu hj))
      (Finset.subset_union_left (Finset.subset_union_right
        (Finset.mem_add.mpr ⟨i, hu hi, j, hu hj, rfl⟩)))
  have he : tag w g ^ 2 = tag w a ^ 2 * tag w f := by
    rw [sq, sq, ← hs g hgt, ← hs a hat, show g*g = a*a*f by unfold g f; ring]
    apply tagMul
    intro i hi j hj
    have hm := Finset.add_subset_add hat hat (mulSupp a a hi)
    exact hplus _ (Finset.subset_union_left (Finset.subset_union_right hm)) _
      (hts (hft hj)) (Finset.subset_union_right (Finset.mem_add.mpr ⟨i, hm, j, hft hj, rfl⟩))
  obtain ⟨q, hq⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
    (show tag w a ^ 2 ∣ tag w g ^ 2 from ⟨_, he⟩)
  obtain ⟨u, hu, h⟩ := hb w a g q ha hg h0 (tagZero w a h0 fun i hi ↦ hz i (hts (hat hi))) hq
  have ha0 : a ≠ 0 := fun e ↦ h0 (by simp [e])
  have hp : p = eval 1 q := by
    apply mul_left_cancel₀ ha0
    change g = _
    rw [← tagEval w g, hq, eval_mul, tagEval]
  have hdeg : q.natDegree ≤ d := by
    by_cases hq0 : q = 0
    · simp [hq0]
    have ht0 : tag w a ≠ 0 := fun e ↦ ha0 (by rw [← tagEval w a, e, eval_zero])
    have hdg : (tag w g).natDegree ≤ d := by
      rw [tagSum]
      exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦
        (natDegree_monomial_le _).trans (hw i (hts (hgt hi)))
    rw [hq, natDegree_mul ht0 hq0] at hdg
    omega
  rw [hp]
  apply le_trans _ hu
  apply Finset.card_le_card
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow, eval_finsetSum]
  apply sumSupp
  intro i hi
  simpa using h i (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hdeg))

private noncomputable def euler (p : P) : P := X * derivative p

private lemma eulerCoeff (p : P) (i : ℕ) : (euler p).coeff i = p.coeff i * i := by
  cases i with
  | zero => simp [euler]
  | succ i => simp [euler, coeff_X_mul, coeff_derivative]

private lemma eulerDeg (p : P) : (euler p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [eulerCoeff, coeff_eq_zero_of_natDegree_lt hi, zero_mul]

private lemma eulerDvd {n : ℕ} {p : P} (hp : X ^ n ∣ p) : X ^ n ∣ euler p := by
  refine X_pow_dvd_iff.mpr fun i hi ↦ ?_
  rw [eulerCoeff, X_pow_dvd_iff.mp hp i hi, zero_mul]

private lemma constPow (p : P) (n : ℕ) : (p ^ n).coeff 0 = p.coeff 0 ^ n := by
  simp only [coeff_zero_eq_eval_zero, eval_pow]

private lemma constNe {p : P} (h : p.coeff 0 ≠ 0) : p ≠ 0 :=
  fun e ↦ h (by simp [e])

private lemma smallEq {p q : P} {n : ℕ} (h : X ^ n ∣ p - q)
    (hp : p.natDegree < n) (hq : q.natDegree < n) : p = q := by
  ext i
  by_cases hi : i < n
  · exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp h i hi)
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_le (not_lt.mp hi))]

-- A twisted Euler operator removes one term from the approximation to r / √a.
private noncomputable def twist (a r c : P) :=
  2 * a * euler r - (euler a + 2 * a * c) * r

private lemma twistStep {n : ℕ} {a r g : P} (hr : r.coeff 0 ≠ 0)
    (h : X ^ n ∣ r ^ 2 - a * g ^ 2) (c : P) :
    X ^ n ∣ twist a r c ^ 2 - a * (2 * a) ^ 2 * (euler g - c * g) ^ 2 := by
  have hd := eulerDvd h
  have he : X ^ n ∣ r * twist a r c - 2 * a ^ 2 * g * (euler g - c * g) := by
    convert dvd_sub (dvd_mul_of_dvd_right hd a)
      (dvd_mul_of_dvd_right h (euler a + 2 * a * c)) using 1
    simp only [twist, euler, sq, map_sub, derivative_mul]
    ring
  apply prime_X.pow_dvd_of_dvd_mul_left n (a := r ^ 2)
    (mt X_dvd_iff.mp (by rw [constPow]; exact pow_ne_zero _ hr))
  convert dvd_sub (dvd_mul_of_dvd_left he
    (r * twist a r c + 2 * a ^ 2 * g * (euler g - c * g)))
    (dvd_mul_of_dvd_right h (a * (2 * a) ^ 2 * (euler g - c * g) ^ 2)) using 1
  ring

private lemma squareCancel {u v a : P} (hv : v ≠ 0) (he : u ^ 2 = a * v ^ 2) :
    ∃ z : P, z ^ 2 = a := by
  obtain ⟨z, hz⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
    (show v ^ 2 ∣ u ^ 2 from ⟨a, he.trans (mul_comm _ _)⟩)
  rw [hz, mul_pow, mul_comm a] at he
  exact ⟨z, mul_left_cancel₀ (pow_ne_zero _ hv) he⟩

private lemma nearConst {n : ℕ} {a r g : P} (hn : 0 < n)
    (ha : a.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (h : X ^ n ∣ r ^ 2 - a * g ^ 2) : r.coeff 0 ≠ 0 := by
  have he := X_pow_dvd_iff.mp h 0 hn
  rw [coeff_sub, constPow, mul_coeff_zero, constPow] at he
  exact fun e ↦ (mul_ne_zero ha (pow_ne_zero 2 hg)) (by
    simpa [e] using (sub_eq_zero.mp he).symm)

private lemma twice (a : P) : 2 * a = C (2 : ℂ) * a := by rw [map_ofNat]

private lemma twiceDeg (a : P) : (2 * a).natDegree ≤ a.natDegree := by
  rw [twice]
  exact natDegree_C_mul_le _ _

private lemma twiceConst {a : P} (ha : a.coeff 0 ≠ 0) : (2 * a).coeff 0 ≠ 0 := by
  rw [twice, coeff_C_mul]
  exact mul_ne_zero two_ne_zero ha

private lemma forceSquare (m : ℕ) {a r g : P} {n : ℕ}
    (ha : a.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (h : X ^ n ∣ r ^ 2 - a * g ^ 2) (hm : g.support.card ≤ m)
    (hd : 2 * r.natDegree + 5 ^ m * a.natDegree < n) : ∃ z : P, z ^ 2 = a := by
  induction m generalizing a r g with
  | zero =>
    exact (Nat.not_lt_of_le hm (Finset.card_pos.mpr ⟨0, mem_support_iff.mpr hg⟩)).elim
  | succ m ih =>
    by_cases h0 : ∀ i ∈ g.support, i = 0
    · have hdg : g.natDegree = 0 := h0 _ (natDegree_mem_support_of_ne_zero (constNe hg))
      have le : a.natDegree ≤ 5 ^ (m+1) * a.natDegree :=
        Nat.le_mul_of_pos_left _ (by positivity)
      apply squareCancel (constNe hg) (smallEq h (by rw [natDegree_pow]; omega) _)
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow, hdg]
      omega
    push Not at h0
    obtain ⟨i, hi, hi0⟩ := h0
    let c : P := C (i : ℂ)
    let u := euler g - c * g
    have hu (j : ℕ) : u.coeff j = g.coeff j * (j - (i : ℂ)) := by
      simp only [u, c, coeff_sub, eulerCoeff, coeff_C_mul]
      ring
    have hu0 : u.coeff 0 ≠ 0 := by
      rw [hu]
      exact mul_ne_zero hg (by simpa using hi0)
    have hum : u.support.card ≤ m := by
      have hs : u.support ⊆ g.support.erase i := by
        intro j hj
        simp only [mem_support_iff, hu, Finset.mem_erase] at hj ⊢
        exact ⟨fun e ↦ hj (by simp [e]), left_ne_zero_of_mul hj⟩
      have := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem hi] at this
      omega
    have hd' : (twist a r c).natDegree ≤ a.natDegree + r.natDegree := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (Nat.add_le_add (twiceDeg _) (eulerDeg _))
      · refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
        refine (natDegree_add_le _ _).trans (max_le (eulerDeg _) ?_)
        rw [mul_comm]
        exact (natDegree_C_mul_le _ _).trans (twiceDeg _)
    have hd'' : (a * (2 * a) ^ 2).natDegree ≤ 3 * a.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have := twiceDeg a
      omega
    have hnew := twistStep (nearConst (by omega) ha hg h) h c
    have hn : (a * (2 * a) ^ 2).coeff 0 ≠ 0 := by
      rw [mul_coeff_zero, constPow]
      exact mul_ne_zero ha (pow_ne_zero _ (twiceConst ha))
    obtain ⟨z, hz⟩ := ih hn hu0 hnew hum (by
      have := Nat.mul_le_mul_left (5 ^ m) hd''
      have aux := Nat.le_mul_of_pos_left a.natDegree (show 0 < 5 ^ m by positivity)
      rw [pow_succ, mul_assoc (5 ^ m), mul_left_comm (5 ^ m) 5] at hd
      rw [mul_left_comm (5 ^ m) 3] at this
      omega)
    exact squareCancel (constNe (twiceConst ha)) hz

private lemma scalarCard (c : ℂ) (a : P) : (C c * a).support.card ≤ a.support.card := by
  apply Finset.card_le_card
  intro i hi
  rw [mem_support_iff, coeff_C_mul] at hi
  exact mem_support_iff.mpr (right_ne_zero_of_mul hi)

private lemma powCard (p : P) (n : ℕ) : (p ^ n).support.card ≤ p.support.card ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (C (R := ℂ)), support_C one_ne_zero]
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulCard _ _).trans (Nat.mul_le_mul_right _ ih)

-- Newton iteration for the inverse square root of f / a, with denominators cleared.
private lemma newton (k m : ℕ) :
    ∃ b : ℕ, ∀ (a f : P) (d : ℕ), a.support.card ≤ k → f.support.card ≤ k →
      a.coeff 0 ≠ 0 → X ^ d ∣ a - f →
      ∃ u v : P, u.coeff 0 ≠ 0 ∧ u.natDegree ≤ b * a.natDegree ∧
        u.support.card ≤ b ∧ v.support.card ≤ b ∧ X ^ (2 ^ m * d) ∣ a * u ^ 2 - f * v ^ 2 := by
  induction m with
  | zero =>
    refine ⟨1, fun a f d _ _ _ h ↦ ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp
    · simp
    · simpa using powCard a 0
    · simpa using powCard f 0
    · simpa using h
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨1 + 3 * b + k * b ^ 3 + b * (k * b ^ 2 + k * b ^ 2),
      fun a f d ha hf ha0 h ↦ ?_⟩
    obtain ⟨u, v, hu, hdu, hcu, hcv, he⟩ := hb a f d ha hf ha0 h
    refine ⟨2 * (a * u ^ 3), v * (3 * (a * u ^ 2) - f * v ^ 2), ?_, ?_, ?_, ?_, ?_⟩
    · apply twiceConst
      rw [mul_coeff_zero, constPow]
      exact mul_ne_zero ha0 (pow_ne_zero _ hu)
    · apply (twiceDeg _).trans
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
      simp only [add_mul, one_mul, mul_assoc]
      omega
    · rw [twice]
      have hh := (scalarCard (2 : ℂ) _).trans ((mulCard a (u ^ 3)).trans
        (Nat.mul_le_mul ha ((powCard _ _).trans (Nat.pow_le_pow_left hcu 3))))
      omega
    · have h3 : (3 * (a * u ^ 2)).support.card ≤ k * b ^ 2 := by
        rw [← map_ofNat (C (R := ℂ)) 3]
        exact (scalarCard _ _).trans ((mulCard _ _).trans
          (Nat.mul_le_mul ha ((powCard _ _).trans (Nat.pow_le_pow_left hcu 2))))
      have h4 := (mulCard f (v ^ 2)).trans (Nat.mul_le_mul hf
        ((powCard _ _).trans (Nat.pow_le_pow_left hcv 2)))
      exact (mulCard _ _).trans ((Nat.mul_le_mul hcv
        ((subCard _ _).trans (Nat.add_le_add h3 h4))).trans (Nat.le_add_left _ _))
    · rw [pow_succ, mul_right_comm, pow_mul]
      convert dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd he 2) (4 * (a * u ^ 2) - f * v ^ 2)
        using 1
      ring

private lemma approxRoot (k m : ℕ) :
    ∃ b : ℕ, ∀ (a p : P) (d : ℕ), 0 < d → a.support.card ≤ k → (p ^ 2).support.card ≤ k →
      a.coeff 0 ≠ 0 → p.coeff 0 ≠ 0 → X ^ d ∣ a - p ^ 2 →
      ∃ u g : P, u.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧ u.natDegree ≤ b * a.natDegree ∧
        u.support.card ≤ b ∧ g.support.card ≤ b ∧
        X ^ (2 ^ m * d) ∣ (u * p) ^ 2 - a * g ^ 2 := by
  obtain ⟨b, hb⟩ := newton k m
  refine ⟨1 + b + k * b, fun a p d hd ha hp ha0 hp0 h ↦ ?_⟩
  obtain ⟨u, v, hu, hdu, hcu, hcv, he⟩ := hb a (p ^ 2) d ha hp ha0 h
  have he' : X ^ (2 ^ m * d) ∣ (a * u * p) ^ 2 - a * (p ^ 2 * v) ^ 2 := by
    convert dvd_mul_of_dvd_left he (a * p ^ 2) using 1
    ring
  have hau : (a * u).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero]
    exact mul_ne_zero ha0 hu
  refine ⟨a * u, p ^ 2 * v, hau, ?_, ?_, ?_, ?_, he'⟩
  · have hh := X_pow_dvd_iff.mp he' 0 (by positivity)
    rw [coeff_sub, constPow, mul_coeff_zero, mul_coeff_zero a ((p ^ 2 * v) ^ 2), constPow] at hh
    intro hz
    exact (pow_ne_zero 2 (mul_ne_zero hau hp0)) (by
      simpa [hz] using (sub_eq_zero.mp hh))
  · apply natDegree_mul_le.trans
    rw [add_mul, add_mul, one_mul]
    omega
  · exact (mulCard _ _).trans ((Nat.mul_le_mul ha hcu).trans (Nat.le_add_left _ _))
  · exact (mulCard _ _).trans ((Nat.mul_le_mul hp hcv).trans (Nat.le_add_left _ _))

-- Descend to a smaller exponent whenever the current gap is too small.
private lemma gap (c : ℕ → ℕ) (k m : ℕ) :
    ∃ b : ℕ, ∀ (s : Finset ℕ) (d : ℕ), d ∈ s → 0 < d → (s.filter (· < d)).card ≤ k →
      ∃ l ≤ b, ∃ e ∈ s, 0 < e ∧ 2 ^ m * d ≤ 2 ^ l * e ∧
        ∀ i ∈ s, i < e → c l * i < 2 ^ l * e := by
  induction k generalizing m with
  | zero =>
    refine ⟨m, fun s d hd hpos hk ↦ ⟨m, le_rfl, d, hd, hpos, le_rfl, ?_⟩⟩
    intro i hi hi'
    have hp := Finset.card_pos.mpr (show (s.filter (· < d)).Nonempty from
      ⟨i, Finset.mem_filter.mpr ⟨hi, hi'⟩⟩)
    omega
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (c m)
    refine ⟨max m b, fun s d hd hpos hk ↦ ?_⟩
    by_cases h : ∀ i ∈ s, i < d → c m * i < 2 ^ m * d
    · exact ⟨m, le_max_left _ _, d, hd, hpos, le_rfl, h⟩
    push Not at h
    obtain ⟨i, hi, hi', hbad⟩ := h
    have hip : 0 < i := by
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle, mul_zero] at hbad
      exact (not_le.mpr (by positivity)) hbad
    have hs : s.filter (· < i) ⊂ s.filter (· < d) := by
      refine ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        (Finset.mem_filter.mp hj).2.trans hi'⟩, ?_⟩
      intro hin
      exact lt_irrefl i (Finset.mem_filter.mp (hin (Finset.mem_filter.mpr ⟨hi, hi'⟩))).2
    have hlt := Finset.card_lt_card hs
    obtain ⟨l, hl, e, he, he0, he', hg⟩ := hb s i hi hip (by omega)
    have hpow : c m ≤ 2 ^ c m := (Nat.lt_two_pow_self).le
    exact ⟨l, hl.trans (le_max_right _ _), e, he, he0,
      hbad.trans ((Nat.mul_le_mul_right i hpow).trans he'), hg⟩

private lemma cutoff (f : P) (d : ℕ) :
    ∃ a : P, a.support = f.support.filter (· < d) ∧ X ^ d ∣ a - f := by
  let a := ∑ i ∈ f.support.filter (· < d), C (f.coeff i) * X ^ i
  have hc (j : ℕ) : a.coeff j = if j < d then f.coeff j else 0 := by
    unfold a
    rw [finsetSum_coeff]
    by_cases hj : j < d
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro i _ hne
        rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
      · intro hn
        have hz : f.coeff j = 0 := by
          by_contra he
          exact hn (Finset.mem_filter.mpr ⟨mem_support_iff.mpr he, hj⟩)
        simp [hz]
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro i hi
      rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt
        ((Finset.mem_filter.mp hi).2.trans_le (not_lt.mp hj)))]
  refine ⟨a, ?_, X_pow_dvd_iff.mpr fun j hj ↦ ?_⟩
  · ext j
    by_cases hj : j < d <;> simp [mem_support_iff, hc, hj]
  · rw [coeff_sub, hc, ite_eq_left hj, sub_self]

private lemma nearSupport {r s : P} {n : ℕ} (hr : r.coeff 0 ≠ 0)
    (h : X ^ n ∣ r ^ 2 - s ^ 2) (hd : r.natDegree < n) : r.support ⊆ s.support := by
  rw [sq_sub_sq] at h
  intro i hi
  have hlt := (le_natDegree_of_mem_supp i hi).trans_lt hd
  rw [mem_support_iff] at hi ⊢
  intro he
  by_cases hp : X ∣ r + s
  · have hm : ¬ X ∣ r - s := by
      intro hm
      have ha := X_dvd_iff.mp hp
      have hb := X_dvd_iff.mp hm
      rw [coeff_add] at ha
      rw [coeff_sub] at hb
      exact hr (by linear_combination (ha + hb) / 2)
    have hz := X_pow_dvd_iff.mp (prime_X.pow_dvd_of_dvd_mul_right n hm h) i hlt
    exact hi (by simpa [he] using hz)
  · have hz := X_pow_dvd_iff.mp (prime_X.pow_dvd_of_dvd_mul_left n hp h) i hlt
    exact hi (by simpa [he] using hz)

-- A suitable gap and sufficiently many Newton steps give a sparse multiple u * p.
private lemma sparseMultiple (k : ℕ) :
    ∃ b : ℕ, ∀ p : P, p.coeff 0 ≠ 0 → 0 < p.natDegree → (p ^ 2).support.card ≤ k + 1 →
      ∃ u z g : P, u.coeff 0 ≠ 0 ∧ u.support.card ≤ b ∧ g.support.card ≤ b ∧
        z.coeff 0 ≠ 0 ∧ (z ^ 2).support.card ≤ k ∧ (u * p).support ⊆ (z * g).support := by
  choose b hb using approxRoot (k + 1)
  let c (m : ℕ) := 2 * (2 * b m + 5 ^ b m)
  obtain ⟨l, hl⟩ := gap c (k + 1) 1
  refine ⟨(Finset.range (l + 1)).sup b, fun p hp hd hk ↦ ?_⟩
  have hp2 : (p ^ 2).coeff 0 ≠ 0 := by rw [constPow]; exact pow_ne_zero _ hp
  have hdeg : 0 < (p ^ 2).natDegree := by rw [natDegree_pow]; omega
  obtain ⟨m, hm, d, hmem, hd0, hn, hgap⟩ :=
    hl (p ^ 2).support _ (natDegree_mem_support_of_ne_zero (constNe hp2)) hdeg
      ((Finset.card_filter_le _ _).trans hk)
  obtain ⟨a, ha, hh⟩ := cutoff (p ^ 2) d
  have ha0 : a.coeff 0 ≠ 0 := mem_support_iff.mp (by
    rw [ha]
    exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr hp2, hd0⟩)
  have hka : a.support.card ≤ k := by
    have hs : a.support ⊂ (p ^ 2).support := by
      rw [ha]
      exact ⟨Finset.filter_subset _ _,
        fun he ↦ lt_irrefl d (Finset.mem_filter.mp (he hmem)).2⟩
    have := Finset.card_lt_card hs
    omega
  obtain ⟨u, g, hu, hg, hdu, hcu, hcg, he⟩ :=
    hb m a p d hd0 (hka.trans (Nat.le_succ _)) hk ha0 hp hh
  have hda := natDegree_mem_support_of_ne_zero (constNe ha0)
  rw [ha, Finset.mem_filter] at hda
  have hsmall := hgap a.natDegree hda.1 hda.2
  have hbound : 2 * (u * p).natDegree + 5 ^ b m * a.natDegree < 2 ^ m * d := by
    have hmul : (u * p).natDegree ≤ u.natDegree + p.natDegree := natDegree_mul_le
    rw [natDegree_pow, pow_one] at hn
    unfold c at hsmall
    rw [mul_assoc, add_mul, mul_assoc] at hsmall
    omega
  obtain ⟨z, hz⟩ := forceSquare (b m) ha0 hg he hcg hbound
  have hm' : b m ≤ (Finset.range (l + 1)).sup b :=
    Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega : m < l + 1))
  refine ⟨u, z, g, hu, hcu.trans hm', hcg.trans hm', ?_, hz ▸ hka, ?_⟩
  · rw [← hz, constPow] at ha0
    exact fun e ↦ ha0 (by simp [e])
  · apply nearSupport (n := 2 ^ m * d) _ _ (by omega)
    · rw [mul_coeff_zero]
      exact mul_ne_zero hu hp
    · rw [mul_pow z, hz]
      exact he

private lemma normalizedBound (k : ℕ) :
    ∃ b : ℕ, ∀ p : P, p.coeff 0 ≠ 0 → (p ^ 2).support.card ≤ k → p.support.card ≤ b := by
  induction k with
  | zero =>
    refine ⟨0, fun p hp hk ↦ ?_⟩
    have h := Finset.card_pos.mpr (support_nonempty.mpr (pow_ne_zero 2 (constNe hp)))
    omega
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨m, hm⟩ := sparseMultiple k
    obtain ⟨l, hl⟩ := sparseQuotient (k + 1 + m + b * m)
    refine ⟨max 1 l, fun p hp hk ↦ ?_⟩
    by_cases hd : p.natDegree = 0
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd
      have hc : c ≠ 0 := by simpa using hp
      rw [support_C hc, Finset.card_singleton]
      exact le_max_left _ _
    obtain ⟨u, z, g, hu, hcu, hcg, hz, hkz, hs⟩ := hm p hp (Nat.pos_of_ne_zero hd) hk
    have hcard := (Finset.card_le_card hs).trans
      ((mulCard z g).trans (Nat.mul_le_mul (hb z hz hkz) hcg))
    exact (hl u p hu (by omega) (by omega) (by omega)).trans (le_max_right _ _)

private lemma shiftCard (n : ℕ) (p : P) : (X ^ n * p).support.card = p.support.card := by
  apply le_antisymm
  · simpa [support_X_pow] using mulCard (X ^ n) p
  · have hs : p.support.image (· + n) ⊆ (X ^ n * p).support := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rwa [mem_support_iff, coeff_X_pow_mul, ← mem_support_iff]
    simpa [Finset.card_image_of_injective _ (add_left_injective n)] using Finset.card_le_card hs

private lemma termBound (k : ℕ) :
    ∃ b : ℕ, ∀ p : P, (p ^ 2).support.card ≤ k → p.support.card ≤ b := by
  obtain ⟨b, hb⟩ := normalizedBound k
  refine ⟨b, fun p hp ↦ ?_⟩
  by_cases hz : p = 0
  · simp [hz]
  let n := p.natTrailingDegree
  obtain ⟨q, hq⟩ : X ^ n ∣ p :=
    X_pow_dvd_iff.mpr fun _ hi ↦ coeff_eq_zero_of_lt_natTrailingDegree hi
  have hq0 : q.coeff 0 ≠ 0 := by
    have hn : p.coeff n ≠ 0 := trailingCoeff_ne_zero.mpr hz
    rw [hq, coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self] at hn
    exact hn
  rw [hq, mul_pow, ← pow_mul, shiftCard] at hp
  rw [hq, shiftCard]
  exact hb q hq0 hp

/-- **Schinzel's theorem on squares of sparse polynomials.** The Erdős–Rényi conjecture holds:
there is a function $f : \mathbb{N} \to \mathbb{N}$ such that for every integer $k \ge 1$, every
complex polynomial $p$ with at least $f(k)$ nonzero coefficients has a square $p^2$ with at least
$k$ nonzero coefficients.

Schinzel (Acta Arith. 49 (1987) 55-70) proved that the number of terms of $g \in \mathbb{C}[x]$
is bounded in terms of the number of terms of $g^2$; Fuchs, Mantova and Zannier
(arXiv:1412.4548, Thm 1.1) give a uniform version.

Source: C.
Fuchs, V. Mantova and U. Zannier, On fewnomials, integral points and a toric version of
Bertini's theorem (2017), arXiv:1412.4548, https://arxiv.org/abs/1412.4548. Moved from
`OpenConjectures/Analysis/SparsePolynomialSquareTermBound`.
-/
public theorem conjecture_holds : conjecture := by
  choose b hb using termBound
  refine ⟨fun k ↦ b k + 1, fun k _ p hp ↦ ?_⟩
  by_contra! h
  exact Nat.not_succ_le_self _ (hp.trans (hb k p h.le))

end MathlibExt.Analysis.SparsePolynomialSquareTermBoundWanted
