/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MethodOfTypes
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.RegularPairing
import MathlibExt.Combinatorics.RegularPairingSparse
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.InformationTheory.Pinsker
import MathlibExt.InformationTheory.LogSum
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Entropy of zero-sum stars

The marginal law of a uniformly chosen slot is the law of the center. An individual slot need
not have this law. We compare the distributions after deleting each slot in turn, and use the
entropy identity only for the average of these comparisons.
-/

noncomputable section

namespace MathlibExt.Combinatorics.RegularPairing

open Finset Real MathlibExt.InformationTheory.Pinsker

variable {d p : ℕ} [NeZero p]

private abbrev StarRow (d p : ℕ) := ZMod p × (Fin d → ZMod p)
private abbrev Rest {d : ℕ} (j : Fin d) := {i : Fin d // i ≠ j}
private abbrev H {ι : Type} [Fintype ι] (f : ι → ℝ) := ∑ i, negMulLog (f i)
private abbrev D {ι : Type} [Fintype ι] (f g : ι → ℝ) := ∑ i, f i * log (f i / g i)

private structure Law (d p : ℕ) [NeZero p] where
  T : StarRow d p → ℝ
  A : ZMod p → ℝ
  P : ZMod p × ZMod p → ℝ
  t0 : ∀ s, 0 ≤ T s
  a0 : ∀ a, 0 ≤ A a
  p0 : ∀ ab, 0 ≤ P ab
  t1 : ∑ s, T s = 1
  a1 : ∑ a, A a = 1
  p1 : ∑ ab, P ab = 1
  valid : ∀ s, T s ≠ 0 → ∑ i, s.2 i = 0
  symm : ∀ a b, P (a, b) = P (b, a)
  row : ∀ a, ∑ b, P (a, b) = A a
  center : ∀ f : ZMod p → ℝ, ∑ s, T s * f s.1 = ∑ a, A a * f a
  slots : ∀ f : ZMod p × ZMod p → ℝ,
    ∑ s, T s * (∑ i, f (s.1, s.2 i)) = d * ∑ ab, P ab * f ab

private lemma split_sum {M : Type} [AddCommMonoid M] (j : Fin d) (f : Fin d → M) :
    ∑ i, f i = f j + ∑ i : Rest j, f i := by
  rw [Fintype.sum_eq_add_sum_compl j]
  congr 1
  exact sum_subtype _ (by simp) f

private lemma sum_zero_rows {M : Type} [AddCommMonoid M] (j : Fin d)
    (f : (Rest j → ZMod p) → M) :
    (∑ y : Fin d → ZMod p, if ∑ i, y i = 0 then f (fun i ↦ y i) else 0) = ∑ y, f y := by
  let e := Equiv.funSplitAt j (ZMod p)
  refine (Fintype.sum_equiv e _ (fun t ↦ if t.1 = -(∑ i, t.2 i) then f t.2 else 0)
    (fun y ↦ ?_)).trans ?_
  · rw [split_sum j y]; simp only [add_eq_zero_iff_eq_neg]; rfl
  · rw [Fintype.sum_prod_type_right]; simp

private lemma split_kl {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≠ 0 → g i ≠ 0) :
    D f g = -H f - ∑ i, f i * log (g i) := by
  rw [H, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : f i = 0
  · simp [hi, negMulLog_def]
  rw [log_div hi (h i hi), negMulLog_def]; ring

namespace Law

variable (L : Law d p)

private def gap := (d : ℝ) / 2 * H L.P - H L.T

private lemma marginal (f : ZMod p → ℝ) :
    ∑ ab, L.P ab * f ab.1 = ∑ a, L.A a * f a := by
  rw [Fintype.sum_prod_type]; simp only [← sum_mul, L.row]

private lemma other (f : ZMod p → ℝ) :
    ∑ ab, L.P ab * f ab.2 = ∑ a, L.A a * f a := by
  rw [← L.marginal f]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a,b⟩ ↦ by simp [L.symm a b]

private lemma center_ne (a b : ZMod p) (h : L.P (a, b) ≠ 0) : L.A a ≠ 0 :=
  ne_of_gt ((lt_of_le_of_ne (L.p0 _) (Ne.symm h)).trans_le
    ((single_le_sum (f := fun z ↦ L.P (a,z)) (fun _ _ ↦ L.p0 _) (mem_univ b)).trans_eq (L.row a)))

private lemma occupied (s : StarRow d p) (hs : L.T s ≠ 0) (i : Fin d) :
    L.P (s.1, s.2 i) ≠ 0 := by
  intro h
  let f := fun ab : ZMod p × ZMod p ↦ if ab = (s.1, s.2 i) then (1 : ℝ) else 0
  have nn (a) : 0 ≤ f a := by unfold f; split <;> simp
  have hh := L.slots f
  have pos : 0 < ∑ u, L.T u * ∑ j, f (u.1, u.2 j) := by
    refine sum_pos' (fun u _ ↦ mul_nonneg (L.t0 u) (sum_nonneg (fun _ _ ↦ nn _)))
      ⟨s, mem_univ _, mul_pos (lt_of_le_of_ne (L.t0 _) hs.symm) ?_⟩
    exact sum_pos' (fun _ _ ↦ nn _) ⟨i, mem_univ _, by simp [f]⟩
  rw [hh] at pos
  simp [f, mul_ite, h] at pos

private def ref (q : ZMod p × ZMod p → ℝ) (j : Fin d) (s : StarRow d p) : ℝ :=
  if ∑ i, s.2 i = 0 then L.A s.1 * ∏ i : Rest j, q (s.1, s.2 i) else 0

private structure Rows (q : ZMod p × ZMod p → ℝ) : Prop where
  nn : ∀ a, 0 ≤ q a
  prob : ∀ a, L.A a ≠ 0 → ∑ b, q (a, b) = 1
  ne : ∀ a b, L.P (a, b) ≠ 0 → q (a, b) ≠ 0

variable {q : ZMod p × ZMod p → ℝ}

private lemma ref_one (hq : L.Rows q) (j : Fin d) : ∑ s, L.ref q j s = 1 := by
  rw [Fintype.sum_prod_type, ← L.a1]
  apply sum_congr rfl; intro a _
  unfold ref
  rw [sum_zero_rows j (fun y ↦ L.A a * ∏ i : Rest j, q (a,y i)), ← mul_sum,
    ← Fintype.prod_sum (fun _ : Rest j ↦ fun b ↦ q (a, b))]
  by_cases h : L.A a = 0
  · rw [h, zero_mul]
  simp [hq.prob a h]

private lemma ref_ne (hq : L.Rows q) (j : Fin d) (s : StarRow d p) (h : L.T s ≠ 0) :
    L.ref q j s ≠ 0 := by
  rw [ref, ite_eq_left (L.valid s h)]
  exact mul_ne_zero (L.center_ne _ _ (L.occupied s h j))
    (prod_ne_zero_iff.mpr fun i _ ↦ hq.ne _ _ (L.occupied s h i))

private lemma pinsker (hq : L.Rows q) (j : Fin d) :
    (∑ s, |L.T s - L.ref q j s|) ^ 2 ≤ 2 * D L.T (L.ref q j) := by
  refine csiszar_kullback_pinsker_of_support _ _ L.t0 (fun s ↦ ?_) L.t1 (L.ref_one hq j)
    (fun s h ↦ by_contra fun hs ↦ L.ref_ne hq j s hs h)
  unfold ref; split
  · exact mul_nonneg (L.a0 _) (prod_nonneg fun _ _ ↦ hq.nn _)
  · exact le_rfl

private lemma sum_kl (hq : L.Rows q) :
    ∑ j, D L.T (L.ref q j) = d * (H L.A - H L.T) -
      (d - 1 : ℝ) * (d * ∑ ab, L.P ab * log (q ab)) := by
  have calcLog (s : StarRow d p) :
      ∑ j, L.T s * log (L.ref q j s) = d * (L.T s * log (L.A s.1)) +
        (d - 1 : ℝ) * (L.T s * ∑ i, log (q (s.1, s.2 i))) := by
    by_cases hs : L.T s = 0
    · simp [hs]
    let f := fun i ↦ log (q (s.1, s.2 i))
    have e (j : Fin d) : log (L.ref q j s) = log (L.A s.1) + ((∑ i, f i) - f j) := by
      have m : ∀ i ∈ (univ : Finset (Rest j)), q (s.1, s.2 i) ≠ 0 :=
        fun i _ ↦ hq.ne _ _ (L.occupied s hs i)
      rw [ref, ite_eq_left (L.valid s hs), log_mul (L.center_ne _ _ (L.occupied s hs j))
        (prod_ne_zero_iff.mpr m), log_prod m, split_sum j f, add_sub_cancel_left]
    simp_rw [e]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, f]; ring
  simp_rw [fun j ↦ split_kl L.T (L.ref q j) (L.ref_ne hq j)]
  rw [sum_sub_distrib, sum_comm (f := fun j s ↦ L.T s * log (L.ref q j s))]
  simp_rw [calcLog]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, L.center (fun a ↦ log (L.A a)),
    L.slots (fun ab ↦ log (q ab))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, H, negMulLog_def,
    neg_mul, sum_neg_distrib]; ring

private lemma second_ne (a b : ZMod p) (h : L.P (a, b) ≠ 0) : L.A b ≠ 0 :=
  L.center_ne b a (by rwa [L.symm b a])

private lemma pair_pinsker :
    (∑ ab, |L.P ab - L.A ab.1 * L.A ab.2|) ^ 2 ≤ 2 * (2 * H L.A - H L.P) := by
  let R := fun ab : ZMod p × ZMod p ↦ L.A ab.1 * L.A ab.2
  have ac (ab) (h : L.P ab ≠ 0) : R ab ≠ 0 :=
    mul_ne_zero (L.center_ne _ _ h) (L.second_ne _ _ h)
  have prob : ∑ ab, R ab = 1 := by
    rw [Fintype.sum_prod_type]; simp only [R, ← mul_sum, L.a1, mul_one]
  refine (csiszar_kullback_pinsker_of_support _ R L.p0 (fun ab ↦ mul_nonneg (L.a0 _) (L.a0 _))
    L.p1 prob (fun ab h ↦ by_contra fun he ↦ ac ab he h)).trans_eq ?_
  have split (ab) : L.P ab * log (R ab) = L.P ab * log (L.A ab.1) + L.P ab * log (L.A ab.2) := by
    by_cases h : L.P ab = 0
    · simp [h]
    dsimp [R]; rw [log_mul (L.center_ne _ _ h) (L.second_ne _ _ h), mul_add]
  change 2 * D L.P R = _
  rw [split_kl _ _ ac]
  simp_rw [split]
  rw [sum_add_distrib, L.marginal (fun a ↦ log (L.A a)), L.other (fun a ↦ log (L.A a))]
  simp only [H, negMulLog_def, neg_mul, sum_neg_distrib]; ring

private lemma independent : L.Rows (fun ab ↦ L.A ab.2) :=
  ⟨fun _ ↦ L.a0 _, fun _ _ ↦ L.a1, L.second_ne⟩

private lemma info_le (hd : 3 ≤ d) : (d - 2 : ℝ) * (2 * H L.A - H L.P) ≤ 2 * L.gap := by
  let q := fun ab : ZMod p × ZMod p ↦ L.P ab / L.A ab.1
  have hq : L.Rows q := by
    refine ⟨fun ab ↦ div_nonneg (L.p0 _) (L.a0 _), fun a ha ↦ ?_,
      fun a b h ↦ div_ne_zero h (L.center_ne a b h)⟩
    simp only [q, ← sum_div, L.row, div_self ha]
  have h : 0 ≤ ∑ j, D L.T (L.ref q j) := by
    apply sum_nonneg; intro j _
    linarith [L.pinsker hq j, sq_nonneg (∑ s, |L.T s - L.ref q j s|)]
  have split (ab) : L.P ab * log (q ab) = L.P ab * log (L.P ab) - L.P ab * log (L.A ab.1) := by
    by_cases hh : L.P ab = 0
    · simp [hh]
    dsimp [q]; rw [log_div hh (L.center_ne _ _ hh), mul_sub]
  rw [L.sum_kl hq] at h
  simp_rw [split] at h
  rw [sum_sub_distrib, L.marginal (fun a ↦ log (L.A a))] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  apply (mul_le_mul_iff_right₀ hd').mp
  simp only [gap, H, negMulLog_def, neg_mul, sum_neg_distrib] at h ⊢
  linarith only [h]

private abbrev iid (j : Fin d) := L.ref (fun ab ↦ L.A ab.2) j

-- Only the sum of the divergences admits the usual entropy identity.
private lemma omission (hd : 3 ≤ d) (j : Fin d) : D L.T (L.iid j) ≤ 4 * d * L.gap := by
  have hp : 0 ≤ 2 * H L.A - H L.P := by
    linarith [L.pair_pinsker, sq_nonneg (∑ ab, |L.P ab - L.A ab.1 * L.A ab.2|)]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have low : (d : ℝ) * H L.A - H L.T ≤ 4 * L.gap := by
    have h := L.info_le hd
    unfold gap at *
    linarith only [h, mul_nonneg (sub_nonneg.mpr hd') hp]
  have nn (i : Fin d) (_ : i ∈ univ) : 0 ≤ D L.T (L.iid i) := by
    linarith [L.pinsker L.independent i, sq_nonneg (∑ s, |L.T s - L.iid i s|)]
  refine (single_le_sum nn (mem_univ j)).trans ?_
  unfold iid
  rw [L.sum_kl L.independent, L.other (fun a ↦ log (L.A a))]
  have h := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) d)
  simp only [H, negMulLog_def, neg_mul, sum_neg_distrib] at h ⊢
  linarith only [h]

private lemma iid_prod (j : Fin d) (g : Rest j → ZMod p → ℝ) :
    ∑ s, L.iid j s * (∏ i : Rest j, g i (s.2 i)) = ∏ i, ∑ a, L.A a * g i a := by
  rw [Fintype.sum_prod_type, ← one_mul (∏ i, _), ← L.a1, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  unfold iid ref
  simp only [ite_mul, zero_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_zero_rows j (fun y ↦ L.A a * ∏ i : Rest j, L.A (y i) * g i (y i)),
    ← mul_sum, Fintype.prod_sum (fun i b ↦ L.A b * g i b)]

private def mark (a : ZMod p) : ℝ := if a = 0 then 0 else 1
private abbrev mass := ∑ a, L.A a * mark a

private lemma iid_two (j : Fin d) (i k : Rest j) (ne : i ≠ k) :
    ∑ s, L.iid j s * (mark (s.2 i) * mark (s.2 k)) = L.mass ^ 2 := by
  let f (i l : Rest j) (b : ZMod p) := if i = l then mark b else 1
  have aux (l : Rest j) : (∑ a, L.A a * (f i l a * f k l a)) =
      (if i = l then L.mass else 1) * (if k = l then L.mass else 1) := by
    by_cases h : i = l
    · subst l; simp [f, ne.symm, mass]
    by_cases h' : k = l
    · subst l; simp [f, ne, mass]
    simp [f, h, h', L.a1]
  have h := L.iid_prod j (fun l a ↦ f i l a * f k l a)
  simp_rw [aux, prod_mul_distrib] at h
  simpa [f, sq] using h

-- Tilt only the two-slot event by the inverse of the nonzero mass.
private lemma sparse_pair (hd : 3 ≤ d) (hp : 0 < L.mass) (i k : Fin d) (ne : i ≠ k) :
    (∑ s, L.T s * (mark (s.2 i) * mark (s.2 k))) * -log L.mass ≤
      4 * d * L.gap + L.mass := by
  obtain ⟨j, h, h'⟩ := Fin.exists_ne_and_ne_of_two_lt i k hd
  let u (s : StarRow d p) := mark (s.2 i) * mark (s.2 k)
  let R := L.iid j
  have e : ∑ s, R s * u s = L.mass ^ 2 :=
    L.iid_two j ⟨i, h.symm⟩ ⟨k, h'.symm⟩ (fun he ↦ ne (congrArg Subtype.val he))
  have one : ∑ s, R s = 1 := L.ref_one L.independent j
  have b (s) (_ : s ∈ univ) : L.T s * u s * -log L.mass ≤
      L.T s * log (L.T s / R s) + (R s - L.T s) + R s * u s / L.mass := by
    have nr : 0 ≤ R s := by
      unfold R iid ref; split
      · exact mul_nonneg (L.a0 _) (prod_nonneg fun _ _ ↦ L.a0 _)
      · exact le_rfl
    have hu : u s = 0 ∨ u s = 1 := by unfold u mark; split <;> split <;> simp
    by_cases hs : L.T s = 0
    · rcases hu with h | h <;> rw [h, hs] <;>
        simp only [mul_one, mul_neg, zero_mul, neg_zero, zero_div, log_zero, mul_zero,
          sub_zero, zero_add, add_zero] <;> positivity
    have ht := lt_of_le_of_ne (L.t0 _) (Ne.symm hs)
    have hr := lt_of_le_of_ne nr (Ne.symm (L.ref_ne L.independent j s hs))
    rw [log_div hs hr.ne']
    rcases hu with h | h <;> rw [h]
    · have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr ht)) ht.le
      rw [log_div hr.ne' hs, mul_sub _ _ 1, mul_div_cancel₀ _ hs] at a
      rw [mul_zero (R s), zero_div]
      linarith
    · have a := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (div_pos hr hp) ht)) ht.le
      rw [log_div (div_ne_zero hr.ne' hp.ne') hs, log_div hr.ne' hp.ne', mul_sub _ _ 1,
        mul_div_cancel₀ _ hs] at a
      rw [mul_one (R s)]
      linarith
  have a := sum_le_sum b
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_sub_distrib, one, L.t1, ← sum_div,
    e, sq, mul_div_cancel_right₀ _ hp.ne', sub_self, add_zero] at a
  exact a.trans (add_le_add_left (L.omission hd j) _)

private lemma sparse_gap (hd : 3 ≤ d) (hp : 0 < L.mass) :
    L.mass * -log L.mass ≤ d * (4 * d * L.gap + L.mass) := by
  let u (i k : Fin d) (s : StarRow d p) :=
    if i = k then (0 : ℝ) else mark (s.2 i) * mark (s.2 k)
  have pd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hg : 0 ≤ L.gap := by
    let j : Fin d := ⟨0, by omega⟩
    have h := L.omission hd j
    have z := L.pinsker L.independent j
    by_contra! he
    have := mul_neg_of_pos_of_neg (show 0 < 4 * (d : ℝ) by positivity) he
    linarith [sq_nonneg (∑ s, |L.T s - L.iid j s|)]
  have all (i k : Fin d) : (∑ s, L.T s * u i k s) * -log L.mass ≤
      4 * d * L.gap + L.mass := by
    by_cases h : i = k
    · simpa [u, h] using (show 0 ≤ 4 * (d : ℝ) * L.gap + L.mass by positivity)
    simpa only [u, ite_eq_right h] using L.sparse_pair hd hp i k h
  have hi (i : Fin d) : (∑ s, L.T s * mark (s.2 i)) * -log L.mass ≤
      d * (4 * d * L.gap + L.mass) := by
    have a := sum_le_sum (s := univ) (fun k _ ↦ all i k)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, sum_comm] at a
    have le : L.mass ≤ 1 := by
      refine le_trans (sum_le_sum (g := L.A) ?_) L.a1.le
      intro b _; unfold mark; split <;> simp [L.a0]
    refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum ?_)
      (neg_nonneg.mpr (log_nonpos hp.le le))) a
    intro s _
    rw [← mul_sum]
    by_cases h : L.T s = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (L.t0 s)
    have pos (k) (_ : k ∈ univ) : 0 ≤ u i k s := by
      unfold u mark; split_ifs <;> simp
    by_cases ht : s.2 i = 0
    · simpa [mark, ht] using sum_nonneg pos
    have ex : ∃ k, k ≠ i ∧ s.2 k ≠ 0 := by
      by_contra! he
      have v := L.valid s h
      rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ↦ he k)] at v
      exact ht v
    obtain ⟨k,hk,hv⟩ := ex
    simpa [u, mark, hk.symm, hv] using single_le_sum pos (mem_univ k)
  have a := sum_le_sum (s := univ) (fun i _ ↦ hi i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, sum_comm] at a
  simp_rw [← mul_sum] at a
  rw [L.slots (fun ab ↦ mark ab.2), L.other mark, mul_assoc] at a
  exact (mul_le_mul_iff_right₀ pd).mp a

open scoped ComplexConjugate

private lemma slots_c (f : ZMod p → ℂ) :
    ∑ s, (L.T s : ℂ) * (∑ i, f (s.2 i)) = d * ∑ a, (L.A a : ℂ) * f a := by
  have h (g : ZMod p → ℝ) := (L.slots (fun ab ↦ g ab.2)).trans
    (congrArg ((d : ℝ) * ·) (L.other g))
  apply Complex.ext
  · simpa [Complex.re_sum] using h (fun a ↦ (f a).re)
  · simpa [Complex.im_sum] using h (fun a ↦ (f a).im)

private def fourier (χ : AddChar (ZMod p) ℂ) := ∑ a, (L.A a : ℂ) * χ a

private lemma iid_char (j : Fin d) (χ : AddChar (ZMod p) ℂ) :
    ∑ s, (L.iid j s : ℂ) * χ (s.2 j) = conj (L.fourier χ) ^ (d - 1) := by
  have map (y : Rest j → ZMod p) : χ (-(∑ i, y i)) = ∏ i, conj (χ (y i)) := by
    rw [AddChar.map_neg_eq_conj, ← map_prod]
    congr 1
    suffices ∀ S : Finset (Rest j), χ (∑ i ∈ S, y i) = ∏ i ∈ S, χ (y i) from this _
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]
  let f := fun y : Rest j → ZMod p ↦ ∏ i, (L.A (y i) : ℂ) * conj (χ (y i))
  have e (a : ZMod p) :
      ∑ y, (L.iid j (a,y) : ℂ) * χ (y j) = (L.A a : ℂ) * ∑ y, f y := by
    rw [mul_sum, ← sum_zero_rows j (fun y ↦ (L.A a : ℂ) * f y)]
    refine sum_congr rfl fun y _ ↦ ?_
    unfold iid ref
    split_ifs with h
    · change (∑ i, y i) = 0 at h
      rw [split_sum j y, add_eq_zero_iff_eq_neg] at h
      rw [h, map, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, ← prod_mul_distrib]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [← sum_mul, ← Complex.ofReal_sum, L.a1, Complex.ofReal_one, one_mul]
  unfold f fourier
  rw [← Fintype.prod_sum (fun _ : Rest j ↦ fun a ↦ (L.A a : ℂ) * conj (χ a)), prod_const,
    card_univ, Fintype.card_subtype_compl (· = j)]
  simp [map_sum]

private lemma approx (hd : 3 ≤ d) (χ : AddChar (ZMod p) ℂ) :
    ‖L.fourier χ‖ - ‖L.fourier χ‖ ^ (d - 1) ≤ √(8 * d * L.gap) := by
  let w := conj (L.fourier χ) ^ (d - 1)
  have h (j : Fin d) : ‖(∑ s, (L.T s : ℂ) * χ (s.2 j)) - w‖ ≤ √(8 * d * L.gap) := by
    dsimp [w]
    rw [← L.iid_char j, ← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun s ↦ |L.T s - L.iid j s|) ?_).trans ?_
    · intro s _; rw [← sub_mul, norm_mul, χ.norm_apply, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    · apply Real.le_sqrt_of_sq_le
      linarith only [L.pinsker L.independent j, L.omission hd j]
  have g := (norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun j _ ↦ h j))
  rw [sum_sub_distrib, sum_comm, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at g
  simp_rw [← mul_sum] at g
  rw [L.slots_c χ, ← mul_sub, norm_mul, Complex.norm_natCast] at g
  have pd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have a := (norm_sub_norm_le (L.fourier χ) w).trans ((mul_le_mul_iff_right₀ pd).mp g)
  simpa only [w, norm_pow, Complex.norm_conj] using a

private lemma atom (hd : 3 ≤ d) (hp : d < p) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    (d : ℝ) * L.A a ≤ d - 1 := by
  let b (x : ZMod p) := if x = a then (1 : ℝ) else 0
  have h := L.slots (fun ab ↦ b ab.2)
  rw [L.other b, show ∑ x, L.A x * b x = L.A a by simp [b, mul_ite]] at h
  rw [← h, ← one_mul ((d : ℝ) - 1)]
  conv_rhs => lhs; rw [← L.t1]
  rw [sum_mul]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases hs : L.T s = 0
  · simp [hs]
  have ex : ∃ j, s.2 j ≠ a := by
    by_contra! he
    have hit := L.valid s hs
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hit
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < d) hp)
      ((ZMod.natCast_eq_zero_iff d p).mp ((mul_eq_zero.mp hit).resolve_right ha))
  obtain ⟨j,hj⟩ := ex
  apply mul_le_mul_of_nonneg_left _ (L.t0 s)
  rw [← sum_erase_add _ _ (mem_univ j), show b (s.2 j) = 0 by simp [b, hj], add_zero]
  refine (sum_le_card_nsmul _ _ 1 (fun i _ ↦ by unfold b; split <;> simp)).trans_eq ?_
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, mul_one]

private lemma separation (p : ℕ) [Fact p.Prime] :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ZMod p, a ≠ 0 → (ZMod.stdAddChar a).re ≤ 1 - c := by
  let S := univ.erase (0 : ZMod p)
  obtain ⟨a, ha, lo⟩ := exists_min_image S (fun a ↦ 1 - (ZMod.stdAddChar a).re)
    ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  refine ⟨_, ?_, fun b hb ↦ le_sub_comm.mp (lo b (mem_erase.mpr ⟨hb, mem_univ _⟩))⟩
  have ne : ZMod.stdAddChar a ≠ 1 := fun h ↦ (mem_erase.mp ha).1
    (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p a).mp h)
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply, Complex.normSq_one, map_one, mul_one] at h
  linarith

private lemma fourier_bound [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p)
    {c : ℝ} (hc : 0 < c) (sep : ∀ a : ZMod p, a ≠ 0 → (ZMod.stdAddChar a).re ≤ 1 - c)
    {t : ℝ} (ht : 0 < t) (hm : t ≤ L.mass) (htd : t * d ≤ 1)
    (k : ZMod p) (hk : k ≠ 0) :
    ‖L.fourier (ZMod.stdAddChar.mulShift k)‖ ≤ 2 * √(8 * d * L.gap) / (c * t) := by
  let χ := ZMod.stdAddChar.mulShift k
  let x := ‖L.fourier χ‖
  have spread (a : ZMod p) : L.A a ≤ 1 - t := by
    by_cases h : a = 0
    · subst a
      have he : L.mass = 1 - L.A 0 := by
        unfold mass mark
        simp_rw [show ∀ a : ZMod p, (if a = 0 then (0 : ℝ) else 1) =
          1 - (if a = 0 then 1 else 0) by intro a; split <;> simp]
        simp [mul_sub, sum_sub_distrib, mul_ite, L.a1]
      linarith
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [htd, L.atom hd hp a h]
  have inner (a) : ∑ b, L.A b * (χ (a-b)).re ≤ 1 - c * t := by
    have bound (b) (_ : b ∈ univ) : L.A b * (χ (a-b)).re ≤
        L.A b * ((1 - c) + if b = a then c else 0) := by
      apply mul_le_mul_of_nonneg_left _ (L.a0 b)
      by_cases e : b = a
      · simp [e]
      rw [ite_eq_right e, add_zero]
      exact sep _ (mul_ne_zero hk (sub_ne_zero.mpr (Ne.symm e)))
    apply (sum_le_sum bound).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, L.a1, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    linarith only [mul_le_mul_of_nonneg_left (spread a) hc.le]
  have hs : x ^ 2 ≤ 1 - c * t := by
    have he : (L.fourier χ * conj (L.fourier χ)).re = x ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← he, fourier, map_sum, sum_mul, Complex.re_sum]
    refine (sum_le_sum (g := fun a ↦ L.A a * (1 - c * t)) ?_).trans_eq
      (by rw [← sum_mul, L.a1, one_mul])
    intro a _
    rw [mul_sum, Complex.re_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner a) (L.a0 _))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun b _ ↦ ?_)
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, mul_mul_mul_comm, ← Complex.ofReal_mul]
    simp [Complex.mul_re, mul_assoc]
  have hx : 0 ≤ x := norm_nonneg _
  have hx' : x ≤ 1 := by nlinarith [mul_pos hc ht]
  have low := L.approx hd χ
  have he : x ^ (d - 1) ≤ x ^ 2 := pow_le_pow_of_le_one hx hx' (by omega)
  apply (le_div_iff₀ (mul_pos hc ht)).mpr
  change x * _ ≤ _
  change x - x ^ (d - 1) ≤ _ at low
  nlinarith [mul_le_mul_of_nonneg_left (show c * t ≤ 2 * (1 - x) by nlinarith [sq_nonneg (1-x)]) hx]

private lemma invert (a : ZMod p) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ k : ZMod p, k ≠ 0 → ‖L.fourier (ZMod.stdAddChar.mulShift k)‖ ≤ u) :
    |L.A a - 1 / p| ≤ u := by
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let F := fun k ↦ L.fourier (χ.mulShift k) * χ (k * -a)
  have e : ∑ k, F k = (L.A a : ℂ) * p := by
    unfold F fourier
    simp_rw [sum_mul, mul_assoc, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul, ← mul_add]
    rw [sum_comm]
    simp_rw [← mul_sum, χ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [ZMod.card, add_eq_zero_iff_eq_neg, mul_ite]
  have z : F 0 = 1 := by simp [F, fourier, ← Complex.ofReal_sum, L.a1]
  let f (k : ZMod p) := if k = 0 then (0 : ℂ) else F k
  have he : ∑ k, f k = ((L.A a - 1 / p : ℝ) : ℂ) * p := by
    have ef (k) : f k = F k - if k = 0 then 1 else 0 := by
      by_cases hk : k = 0 <;> simp [f, hk, z]
    simp_rw [ef, sum_sub_distrib, e]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    simp; field_simp
  have le : ‖∑ k, f k‖ ≤ ∑ _ : ZMod p, u := by
    apply norm_sum_le_of_le; intro k _
    by_cases hk : k = 0
    · simpa [f, hk] using hu
    simpa [f, hk, F, norm_mul, χ.norm_apply] using h k hk
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, mul_comm (p : ℝ)] at le
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0 : ℝ) < p)).mp le

private lemma dichotomy (d p : ℕ) [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Law d p,
      (L.mass ≤ exp (-(2 * d : ℝ)) ∧ L.mass * -log L.mass ≤ 8 * (d : ℝ)^2 * L.gap) ∨
      ∀ a, |L.A a - 1 / p| ≤ C * √L.gap ∧
        ∀ b, |L.P (a, b) - L.A a / p| ≤ C * √L.gap := by
  obtain ⟨c, hc, sep⟩ := separation p
  let t := min (exp (-(2 * d : ℝ))) (1 / (d : ℝ))
  have pd : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0 : ℝ) < d := by linarith
  have ht : 0 < t := by unfold t; positivity
  let C := 2 * √(8 * (d : ℝ)) / (c * t)
  have pos : 0 < C := by unfold C; positivity
  refine ⟨C + 2, by positivity, fun L ↦ ?_⟩
  have h := L.info_le hd
  have hi : 0 ≤ 2 * H L.A - H L.P := by
    linarith [L.pair_pinsker, sq_nonneg (∑ ab, |L.P ab - L.A ab.1 * L.A ab.2|)]
  have hi' : 2 * H L.A - H L.P ≤ 2 * L.gap := by nlinarith
  have hg : 0 ≤ L.gap := by linarith
  by_cases low : L.mass ≤ exp (-(2 * d : ℝ))
  · refine .inl ⟨low, ?_⟩
    have nn : 0 ≤ L.mass := sum_nonneg fun a _ ↦
      mul_nonneg (L.a0 _) (by unfold mark; split <;> simp)
    rcases nn.eq_or_lt with he | he
    · rw [← he, zero_mul]; positivity
    have h' := (log_le_log he low).trans_eq (log_exp _)
    linarith only [L.sparse_gap hd he, mul_le_mul_of_nonneg_left h' he.le]
  have uniform (a) : |L.A a - 1 / p| ≤ C * √L.gap := by
    apply L.invert a (by positivity)
    intro k hk
    have le : t * d ≤ 1 := (le_div_iff₀ dp).mp (min_le_right _ _)
    refine (L.fourier_bound hd hp hc sep ht ((min_le_left ..).trans (not_le.mp low).le)
      le k hk).trans_eq ?_
    rw [sqrt_mul (by positivity : 0 ≤ 8 * (d : ℝ))]; unfold C; ring
  refine .inr fun a ↦ ⟨mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _) |>.trans'
    (uniform a), fun b ↦ ?_⟩
  have pair : |L.P (a, b) - L.A a * L.A b| ≤ 2 * √L.gap := by
    refine (single_le_sum (f := fun ab ↦ |L.P ab - L.A ab.1 * L.A ab.2|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ (a, b))).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [L.pair_pinsker, hi', sq_sqrt hg]
  have prod : |L.A a * L.A b - L.A a / p| ≤ C * √L.gap := by
    rw [← mul_one_div, ← mul_sub, abs_mul, abs_of_nonneg (L.a0 a)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((single_le_sum (fun z _ ↦ L.a0 z) (mem_univ a)).trans_eq L.a1)).trans (uniform b)
  linarith [abs_sub_le (L.P (a, b)) (L.A a * L.A b) (L.A a / p)]

end Law

open MathlibExt.InformationTheory.MethodOfTypes
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Filter Topology

variable {n : ℕ}

private abbrev Slot (n d : ℕ) := HalfEdge (fun _ : Fin n ↦ d)
private abbrev Config (n d : ℕ) := Matching (fun _ : Fin n ↦ d)
private abbrev Stars (n d p : ℕ) := Fin n → StarRow d p

private def order (n d : ℕ) : Fin (n * d) ≃ Slot n d :=
  Fintype.equivOfCardEq (by
    change Fintype.card _ = Fintype.card (Σ _ : Fin n, Fin d)
    simp [Fintype.card_sigma])

private def word (s : Stars n d p) (x : Slot n d) := ((s x.1).1, (s x.1).2 x.2)
private def edgeType (s : Stars n d p) := seqType (word s ∘ order n d)
private def centerType (s : Stars n d p) := seqType (Prod.fst ∘ s)
private def δ (s : Stars n d p) :=
  (d : ℝ) / 2 * H (empirical (edgeType s)) - H (empirical (seqType s))
private def fits (s : Stars n d p) (σ : Config n d) : Prop :=
  ∀ x, word s (σ.val x) = (word s x).swap

private lemma empirical_sum {α : Type} [Fintype α] [DecidableEq α] [NeZero n]
    (x : Fin n → α) (f : α → ℝ) :
    (n : ℝ) * (∑ a, empirical (seqType x) a * f a) = ∑ i, f (x i) := by
  rw [mul_sum, ← sum_fiberwise univ x (fun i ↦ f (x i))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ f a) (fun i hi ↦ congrArg f (mem_filter.mp hi).2),
    sum_const, nsmul_eq_mul, empirical, count_seqType, Fintype.card_subtype, ← mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

private lemma law_of_stars [NeZero n] [NeZero d] (s : Stars n d p) (σ : Config n d)
    (hf : fits s σ) (hv : ∀ i, ∑ j, (s i).2 j = 0) :
    ∃ L : Law d p, L.T = empirical (seqType s) ∧ L.A = empirical (centerType s) ∧
      L.P = empirical (edgeType s) := by
  let T := empirical (seqType s)
  let A := empirical (centerType s)
  let P := empirical (edgeType s)
  have dn : (n * d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n * d)
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have center (f : ZMod p → ℝ) : ∑ z, T z * f z.1 = ∑ a, A a * f a := by
    apply mul_left_cancel₀ nn
    unfold A centerType
    rw [empirical_sum s (fun z ↦ f z.1), empirical_sum (Prod.fst ∘ s) f]; rfl
  have edge (f : ZMod p × ZMod p → ℝ) :
      (n * d : ℝ) * (∑ ab, P ab * f ab) = ∑ x, f (word s x) := by
    unfold P edgeType
    rw [← Nat.cast_mul, empirical_sum (word s ∘ order n d)]
    exact (order n d).sum_comp (fun x ↦ f (word s x))
  have slots (f : ZMod p × ZMod p → ℝ) :
      ∑ z, T z * (∑ j, f (z.1,z.2 j)) = d * ∑ ab, P ab * f ab := by
    apply mul_left_cancel₀ nn
    rw [empirical_sum s (fun z ↦ ∑ j, f (z.1,z.2 j)), ← mul_assoc, edge, Fintype.sum_sigma]
    rfl
  have symm (a b) : P (a, b) = P (b, a) := by
    let g (a b : ZMod p) (u : ZMod p × ZMod p) := if u = (a, b) then (1 : ℝ) else 0
    have h : ∑ x, g a b (word s x) = ∑ x, g b a (word s x) := by
      apply Fintype.sum_equiv σ.val; intro x; simp [hf x, g, Prod.ext_iff, and_comm]
    rw [← edge, ← edge] at h
    simpa [g, mul_ite] using mul_left_cancel₀ dn h
  have row (a) : ∑ b, P (a, b) = A a := by
    let g := fun b : ZMod p ↦ if b = a then (1 : ℝ) else 0
    have h := slots (fun ab ↦ g ab.1)
    have eq (s : StarRow d p) : (∑ _j : Fin d, g s.1) = d * g s.1 := by simp
    simp_rw [eq, mul_left_comm (T _), ← mul_sum] at h
    have dd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    have e := mul_left_cancel₀ dd h
    rw [center g, Fintype.sum_prod_type] at e
    simpa [g, mul_ite, ← ite_sum_zero] using e.symm
  refine ⟨⟨T, A, P, empirical_nonneg _, empirical_nonneg _, empirical_nonneg _,
    sum_empirical (NeZero.ne _) _, sum_empirical (NeZero.ne _) _, sum_empirical (NeZero.ne _) _,
    ?_, symm, row, center, slots⟩, rfl, rfl, rfl⟩
  intro z hz
  by_contra ne
  apply hz
  have h : IsEmpty {i // s i = z} := ⟨fun i ↦ ne (i.prop ▸ hv i.val)⟩
  simp [T, empirical, count_seqType]

private lemma halve (σ : Config n d) :
    ∃ S : Finset (Slot n d), S ∪ S.image σ.val = univ ∧ Disjoint S (S.image σ.val) := by
  let e := order n d |>.symm
  let S := univ.filter fun i ↦ e i < e (σ.val i)
  have rev (i) : σ.val i ∈ S ↔ i ∉ S := by
    have h := e.injective.ne (σ.prop i).1
    simp [S, (σ.prop i).2, le_iff_lt_or_eq, h]
  refine ⟨S, eq_univ_of_forall fun i ↦ ?_, disjoint_left.mpr ?_⟩
  · by_cases hi : i ∈ S
    · exact mem_union_left _ hi
    exact mem_union_right _ (mem_image.mpr ⟨σ.val i, (rev i).mpr hi, (σ.prop i).2⟩)
  · intro i h hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (rev j).mp h hj

private def consistent (σ : Config n d) (y : Fin (n * d) → ZMod p × ZMod p) : Prop :=
  ∀ i, y ((order n d).symm (σ.val i)) = (y ((order n d).symm i)).swap

open Classical in
private lemma paired_types [NeZero n] [NeZero d] (σ : Config n d)
    (t : Sym (ZMod p × ZMod p) (n * d)) (hs : ∀ a b, empirical t (a, b) = empirical t (b, a)) :
    (#((typeClass t).filter (consistent σ)) : ℝ) ≤ exp (↑(n * d) * H (empirical t) / 2) := by
  let Q := empirical t
  let w := fun y : Fin (n * d) → ZMod p × ZMod p ↦ y ∘ (order n d).symm
  let U := (typeClass t).filter (consistent σ)
  obtain ⟨S, cov, dis⟩ := halve σ
  let f := fun y (j : S) ↦ w y j.val
  have inj : Set.InjOn f (↑U) := by
    intro y hy z hz eq
    have same (j) (h : j ∈ S) : w y j = w z j := congrFun eq ⟨j, h⟩
    have all (j) : w y j = w z j := by
      rcases mem_union.mp (show j ∈ S ∪ S.image σ.val by rw [cov]; exact mem_univ _) with h|h
      · exact same j h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ((mem_filter.mp hy).2 i).trans ((congrArg Prod.swap (same i hi)).trans
        ((mem_filter.mp hz).2 i).symm)
    funext i; simpa [w] using all (order n d i)
  let q := fun u : S → ZMod p × ZMod p ↦ ∏ j, Q (u j)
  have full : ∑ u, q u = 1 := by
    unfold q; rw [← Fintype.prod_sum (fun _ : S ↦ Q)]
    simp [Q, sum_empirical (NeZero.ne _)]
  have wt (y) (hy : y ∈ U) : q (f y) = exp (-(↑(n * d) * H Q / 2)) := by
    have h : ∏ i, Q (w y i) = exp (-(↑(n * d) * H Q)) := by
      rw [show ∏ i, Q (w y i) = ∏ j, Q (y j) from (order n d).symm.prod_comp (fun j ↦ Q (y j)),
        prod_apply_eq_prod_pow, mem_typeClass.mp (mem_filter.mp hy).1, ← neg_mul]
      exact prod_empirical_pow_count (NeZero.ne _) t
    rw [← cov, prod_union dis, prod_image σ.val.injective.injOn] at h
    have eq (i) : Q (w y (σ.val i)) = Q (w y i) := by
      unfold w; simp only [Function.comp_apply]
      rw [(mem_filter.mp hy).2 i]; exact hs _ _
    simp_rw [eq] at h
    have id : q (f y) = ∏ i ∈ S, Q (w y i) := (prod_attach S (fun i ↦ Q (w y i)))
    rw [id]
    apply (sq_eq_sq₀ (prod_nonneg (fun _ _ ↦ empirical_nonneg _ _)) (exp_pos _).le).mp
    rw [sq, sq, ← exp_add, h]; congr 1; ring
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ (U.image f)) (f := q)
    (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ empirical_nonneg _ _)
  rw [full, sum_image inj, sum_congr rfl wt, sum_const, nsmul_eq_mul, exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at le
  exact le

/-- Relabel all stubs, transporting the matching with them. -/
@[expose] public def relabel (e : Equiv.Perm (HalfEdge (fun _ : Fin n ↦ d))) :
    Equiv.Perm (Matching (fun _ : Fin n ↦ d)) := by
  let f (e : Equiv.Perm (HalfEdge (fun _ : Fin n ↦ d)))
      (σ : Matching (fun _ : Fin n ↦ d)) : Matching (fun _ : Fin n ↦ d) :=
    ⟨e.symm.trans (σ.val.trans e), fun i ↦ ⟨by
      intro h; exact (σ.prop (e.symm i)).1 (by simpa using congrArg e.symm h), by
      simp [(σ.prop _).2]⟩⟩
  exact ⟨f e, f e.symm, fun σ ↦ by ext x : 2; simp [f], fun σ ↦ by ext x : 2; simp [f]⟩

open Classical in
private lemma multiplicity (s : Stars n d p) (y : Fin (n * d) → ZMod p × ZMod p)
    (hy : y ∈ typeClass (edgeType s)) :
    #(univ.filter (fits s)) = #(univ.filter fun σ : Config n d ↦ consistent σ y) := by
  obtain ⟨τ,hτ⟩ := exists_perm_of_seqType_eq (x := word s ∘ order n d) (y := y)
    (mem_typeClass.mp hy).symm
  let e := (order n d).symm.trans (τ.trans (order n d))
  have h (x) : y ((order n d).symm (e x)) = word s x := by
    simpa [e] using congrFun hτ ((order n d).symm x)
  have eq (σ : Config n d) : fits s σ ↔ consistent (relabel e σ) y := by
    unfold consistent; rw [← e.forall_congr_right]
    simp only [relabel, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply, h]; rfl
  exact card_equiv (relabel e) (fun σ ↦ by simp [eq])

open Classical in
private lemma cost_bound [NeZero n] [NeZero d] (s : Stars n d p)
    (hv : ∀ i, ∑ j, (s i).2 j = 0) :
    (#(univ.filter (fits s)) : ℝ) * #(typeClass (seqType s)) ≤
      Fintype.card (Config n d) * ((↑(n * d) : ℝ) + 1) ^ (p*p) * exp (-(n : ℝ) * δ s) := by
  let B := univ.filter (fits s)
  rcases eq_empty_or_nonempty B with he | ⟨σ,hσ⟩
  · rw [show univ.filter (fits s) = ∅ from he, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨L,_,_,e⟩ := law_of_stars s σ (mem_filter.mp hσ).2 hv
  have symm (a b) : empirical (edgeType s) (a, b) = empirical (edgeType s) (b, a) := by
    rw [← e]; exact L.symm a b
  let E := H (empirical (edgeType s))
  let M : ℝ := ↑(n * d)
  have h : (#(typeClass (edgeType s)) : ℝ) * #B ≤
      Fintype.card (Config n d) * exp (M * E / 2) := by
    have eq : #(typeClass (edgeType s)) * #B =
        ∑ σ : Config n d, #((typeClass (edgeType s)).filter (consistent σ)) := by
      rw [← smul_eq_mul, ← sum_const]
      have a := sum_congr (s₁ := typeClass (edgeType s)) rfl (multiplicity s)
      refine a.trans ?_
      simp only [card_filter]; rw [sum_comm]
    rw [← Nat.cast_mul, eq, Nat.cast_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun τ _ ↦ paired_types τ _ symm
  have low := exp_le_pow_mul_card_typeClass (NeZero.ne _) (edgeType s)
  rw [Fintype.card_prod, ZMod.card] at low
  have h' : (#B : ℝ) * exp (M * E) ≤
      Fintype.card (Config n d) * (M + 1) ^ (p*p) * exp (M * E / 2) := by
    refine (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg #B)).trans ?_
    rw [mul_left_comm, mul_comm (#B : ℝ), mul_right_comm (Fintype.card (Config n d) : ℝ),
      mul_comm _ ((M + 1) ^ (p*p))]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  let Z := (n : ℝ) * H (empirical (seqType s))
  refine (mul_le_mul_of_nonneg_left (card_typeClass_le_exp (NeZero.ne n) (seqType s))
    (Nat.cast_nonneg #B)).trans ?_
  have k := mul_le_mul_of_nonneg_right h' (exp_pos (Z - M * E)).le
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add, show M*E + (Z-M*E) = Z by ring] at k
  refine k.trans_eq ?_
  congr 2; unfold Z M E δ; rw [Nat.cast_mul]; ring

private def listing (σ : Config n d) (x : Fin n → ZMod p) : Stars n d p :=
  fun i ↦ (x i, fun j ↦ x (σ.val ⟨i,j⟩).1)

omit [NeZero p] in
private lemma listing_fits (σ : Config n d) (x : Fin n → ZMod p) : fits (listing σ x) σ := by
  rintro ⟨i,j⟩; simp [listing, word, (σ.prop _).2]

private abbrev power (d p : ℕ) [NeZero p] := 2 * (p*p + Fintype.card (StarRow d p))

open Classical in
private lemma small_type [NeZero d] [NeZero n] (hn : d + 1 ≤ n) (s : Stars n d p)
    (hv : ∀ i, ∑ j, (s i).2 j = 0) (h : ↑(power d p) * log n < n * δ s) :
    #(univ.filter (fits s)) * #(typeClass (seqType s)) * Fintype.card (Sym (StarRow d p) n) ≤
      Fintype.card (Config n d) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have poly : ((↑(n * d) : ℝ)+1)^(p*p) * Fintype.card (Sym (StarRow d p) n) ≤
      (n : ℝ) ^ power d p := by
    conv_rhs => rw [power, pow_mul, pow_add]
    have dn := NeZero.pos d
    have le := Nat.mul_le_mul_left n hn
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact pow_le_pow_left₀ (by positivity) (by norm_cast; nlinarith) _
    · exact_mod_cast card_sym_le_pow.trans (Nat.pow_le_pow_left (by nlinarith) _)
  have ex : (n : ℝ) ^ power d p ≤ exp (n * δ s) := by
    simpa only [exp_nat_mul, exp_log pos] using (exp_le_exp.mpr h.le)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (cost_bound s hv) (Nat.cast_nonneg _)).trans ?_
  rw [neg_mul, exp_neg, mul_right_comm _ (exp _)⁻¹, mul_assoc _ _ (Fintype.card _ : ℝ),
    ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (poly.trans ex) (Nat.cast_nonneg _)

open Classical in
private lemma tail_count [NeZero d] [NeZero n] (hn : d + 1 ≤ n) :
    (∑ σ : Config n d, #((kernel p σ).filter fun x ↦
      ↑(power d p) * log n < n * δ (listing σ x))) ≤ Fintype.card (Config n d) := by
  let B := univ.sigma fun σ : Config n d ↦ (kernel p σ).filter fun x ↦
    ↑(power d p) * log n < n * δ (listing σ x)
  let T := univ.filter (fun s : Stars n d p ↦ (∀ i, ∑ j, (s i).2 j = 0) ∧
    ↑(power d p) * log n < n * δ s)
  let w := fun s : Stars n d p ↦ #(univ.filter (fits s))
  let N := Fintype.card (Sym (StarRow d p) n)
  have sub : #B ≤ ∑ s ∈ T, w s := by
    rw [show ∑ s ∈ T, w s = #(T.sigma fun s ↦ univ.filter (fits s)) from (card_sigma ..).symm]
    refine card_le_card_of_injOn (fun z ↦ ⟨listing z.1 z.2, z.1⟩) ?_ ?_
    · rintro ⟨σ,x⟩ h
      obtain ⟨hk,ht⟩ := mem_filter.mp (mem_sigma.mp h).2
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2, ht⟩,
        mem_filter.mpr ⟨mem_univ _, listing_fits σ x⟩⟩
    · rintro ⟨σ,x⟩ _ ⟨τ,y⟩ _ h
      have eq := congrArg Sigma.fst h
      have hxy : x = y := funext fun i ↦ congrArg Prod.fst (congrFun eq i)
      have e : σ = τ := congrArg (fun z : Σ _ : Stars n d p, Config n d ↦ z.2) h
      rw [hxy,e]
  rw [← card_sigma]
  refine sub.trans ?_
  have pos : 0 < N := Fintype.card_pos_iff.mpr ⟨seqType (fun _ : Fin n ↦ (0 : StarRow d p))⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← sum_fiberwise T seqType w, mul_sum]
  conv_rhs => lhs; change Fintype.card (Sym (StarRow d p) n); rw [← card_univ]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun t _ ↦ ?_
  let S := T.filter (fun s ↦ seqType s = t)
  rcases eq_empty_or_nonempty S with e|he
  · change N * (∑ s ∈ S, w s) ≤ _; simp [e]
  obtain ⟨s,hs,max⟩ := exists_max_image S w he
  obtain ⟨hm,ht⟩ := mem_filter.mp hs
  obtain ⟨hv,h⟩ := (mem_filter.mp hm).2
  have le : #S ≤ #(typeClass (seqType s)) := card_le_card fun z hz ↦
    mem_typeClass.mpr ((mem_filter.mp hz).2.trans ht.symm)
  refine (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ max)).trans ?_
  rw [smul_eq_mul, mul_comm N, mul_comm #S]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans (small_type hn s hv h)

/-- A vanishing fraction whose entropy cost is at most logarithmic has bounded numerator
when the fraction is bounded away from one. -/
public theorem bounded_weight {C c : ℝ} (hp : 0 < C) (hc : 0 < c) :
    ∃ K : ℕ, ∀ n k : ℕ, 0 < n → (k : ℝ) / n ≤ exp (-c) →
      (k : ℝ) * -log ((k : ℝ) / n) ≤ C * log n → k ≤ K := by
  let B := 4 * C / c
  have pos : 0 < B := by unfold B; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * C + B * |log B|)
  refine ⟨K, fun n k hn h h' ↦ ?_⟩
  by_contra! ne
  have pk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have le := hK.trans_le (Nat.cast_le.mpr ne.le)
  have big : 2 * C ≤ (k : ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) le.le
  have a := (log_le_log (div_pos pk pn) h).trans_eq (log_exp _)
  rw [log_div pk.ne' pn.ne'] at h' a
  have b := log_le_sub_one_of_pos (div_pos pk pos)
  rw [log_div pk.ne' pos.ne'] at b
  have r : C * (k / B : ℝ) = k * c / 4 := by unfold B; field_simp
  have l : 4 * C * log B ≤ c * (B * |log B|) := by
    rw [← mul_assoc, show c * B = 4 * C by unfold B; field_simp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left b hp.le, r, l, mul_lt_mul_of_pos_left le hc,
    mul_le_mul_of_nonneg_left a (show 0 ≤ (k : ℝ) - C by linarith), h', mul_pos hp hc, hp,
    mul_le_mul_of_nonneg_left big hc.le, mul_pos pk hc]

/-- Each center color has positive density and the frequencies of its partner colors are
within a logarithmically enlarged square-root window. -/
@[expose] public def central (C : ℝ) (σ : Matching (fun _ : Fin n ↦ d)) (x : Fin n → ZMod p) :=
  ∀ a, let N := #(univ.filter fun i ↦ x i = a)
       n ≤ 2 * p * N ∧ ∀ b,
        |(#(univ.filter fun h ↦ x h.1 = a ∧ x (σ.val h).1 = b) : ℝ) - N * d / p| ≤
          C * √(n * log n)

private lemma dense_case [NeZero d] [NeZero n] {C : ℝ} (hc : 0 < C) (σ : Config n d)
    (x : Fin n → ZMod p) (h : ∀ a,
      |empirical (centerType (listing σ x)) a - 1 / p| ≤ C * √(log n / n) ∧
      ∀ b, |empirical (edgeType (listing σ x)) (a, b) -
        empirical (centerType (listing σ x)) a / p| ≤ C * √(log n / n))
    (hl : C * √(log n / n) ≤ 1 / (2 * p)) : central (d * C) σ x := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have pd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  intro a N
  have eq : empirical (centerType (listing σ x)) a = N / (n : ℝ) := by
    rw [centerType, empirical, count_seqType, Fintype.card_subtype]; rfl
  constructor
  · have low := (abs_le.mp ((h a).1.trans hl)).1
    rw [eq] at low
    field_simp at low
    exact_mod_cast (show (n : ℝ) ≤ 2 * p * N by linarith only [low])
  intro b
  have e : ((edgeType (listing σ x) : Multiset _).count (a, b)) =
      #(univ.filter fun y ↦ x y.1 = a ∧ x (σ.val y).1 = b) := by
    rw [edgeType, count_seqType, Fintype.card_subtype]
    exact card_equiv (order n d) (fun i ↦ by simp [word, listing])
  have bound := (h a).2 b
  rw [eq, empirical, e, Nat.cast_mul] at bound
  have nn := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast NeZero.one_le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound (mul_pos pn pd).le).trans_eq ?_)
  · conv_rhs => lhs; rw [← abs_of_pos (mul_pos pn pd)]
    rw [← abs_mul]; exact le_of_eq (congrArg abs (by field_simp))
  · rw [sqrt_div nn, sqrt_mul pn.le]
    have := sqrt_pos_of_pos pn
    field_simp; rw [sq_sqrt pn.le, mul_comm]

open Classical in
/-- Fix `d ≥ 3` and a prime `p > d`. There exists a window constant `C > 0` such that for all
sufficiently large `n` with `nd` even, the expected number of kernel vectors over `ZMod p`
outside the central window `C` in a uniform pairing is at most three. -/
public theorem outside (d p : ℕ) [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Even (n * d) →
      (∑ σ : Matching (fun _ : Fin n ↦ d),
        #((kernel p σ).filter fun x ↦ ¬central C σ x)) ≤
          3 * Fintype.card (Matching (fun _ : Fin n ↦ d)) := by
  have : NeZero d := ⟨by omega⟩
  have dp : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have pp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨B,hB,dich⟩ := Law.dichotomy d p hd hp
  let J : ℝ := power d p
  have hJ : 0 < J := by unfold J power; positivity
  let C := B * √J
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨K,hK⟩ := bounded_weight (C := 8 * d ^ 2 * J) (c := 2 * d) (by positivity) (by positivity)
  have small : Tendsto (fun n : ℕ ↦ C * √(log n / n)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    simpa [Function.comp_def] using ((h.comp tendsto_natCast_atTop_atTop).sqrt.const_mul C)
  refine ⟨d * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (d + 1), sparse d p K hd,
    small.eventually (ge_mem_nhds (by positivity : 0 < 1 / (2 * (p : ℝ))))] with n hn hs hl he
  have : NeZero n := ⟨by omega⟩
  have pn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let heavy (σ : Config n d) (x : Fin n → ZMod p) := J * log n < n * δ (listing σ x)
  let few (x : Fin n → ZMod p) := x ≠ 0 ∧ #(univ.filter fun i ↦ x i ≠ 0) ≤ K
  have split (σ : Config n d) :
      #((kernel p σ).filter fun x ↦ ¬central (d * C) σ x) ≤
        1 + #((kernel p σ).filter few) + #((kernel p σ).filter (heavy σ)) := by
    refine le_trans (card_le_card (t := ({0} ∪ (kernel p σ).filter few) ∪
      (kernel p σ).filter (heavy σ)) ?_) ((card_union_le ..).trans
        (Nat.add_le_add_right ((card_union_le ..).trans (by rw [card_singleton])) _))
    intro x hx
    obtain ⟨hk,notc⟩ := mem_filter.mp hx
    by_cases h : heavy σ x
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,h⟩)
    apply mem_union_left
    by_cases z : x = 0
    · exact mem_union_left _ (mem_singleton.mpr z)
    obtain ⟨L,ht,ha,hp'⟩ := law_of_stars _ σ (listing_fits σ x) (mem_filter.mp hk).2
    have hδ : L.gap = δ (listing σ x) := by rw [Law.gap, ht, hp']; rfl
    have le : (n : ℝ) * L.gap ≤ J * log n := by rw [hδ]; exact not_lt.mp h
    rcases dich L with ⟨hm,hg⟩ | good
    · have eq : L.mass = (#(univ.filter fun i ↦ x i ≠ 0) : ℝ) / n := by
        rw [Law.mass, ha, centerType, eq_div_iff pn.ne', mul_comm, empirical_sum]
        simp only [Law.mark, listing, Function.comp_apply, card_filter, Nat.cast_sum]
        apply sum_congr rfl; intro i _; by_cases h : x i = 0 <;> simp [h]
      refine mem_union_right _ (mem_filter.mpr ⟨hk,z,hK n _ (NeZero.pos _) ?_ ?_⟩)
      · rw [← eq]; exact hm
      · rw [← eq]
        have e := (eq_div_iff pn.ne').mp eq
        rw [← e]
        linarith only [mul_le_mul_of_nonneg_left hg pn.le,
          mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 8 * (d : ℝ)^2)]
    exfalso; apply notc
    refine dense_case hc σ x (fun a ↦ ?_) hl
    have h' : B * √L.gap ≤ C * √(log n / n) := by
      unfold C
      rw [mul_assoc, ← sqrt_mul hJ.le, ← mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((le_div_iff₀ pn).mpr
        (by rwa [mul_comm]))) hB.le
    rw [← ha, ← hp']
    exact ⟨(good a).1.trans h', fun b ↦ ((good a).2 b).trans h'⟩
  apply (sum_le_sum (s := univ) fun σ _ ↦ split σ).trans
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  have a : ∑ σ : Config n d, #((kernel p σ).filter few) ≤ Fintype.card (Config n d) := hs he
  have b : ∑ σ : Config n d, #((kernel p σ).filter (heavy σ)) ≤ Fintype.card (Config n d) :=
    tail_count hn
  refine (Nat.add_le_add (Nat.add_le_add (Nat.le_refl (Fintype.card (Config n d))) a) b).trans_eq ?_
  change _ = 3 * Fintype.card (Config n d)
  ring

end MathlibExt.Combinatorics.RegularPairing
