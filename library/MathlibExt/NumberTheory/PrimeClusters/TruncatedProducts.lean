/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.PrimeClusters.ShiftCoordinates
import Mathlib.Tactic

/-!
# Two truncated Euler products

A pair of subsets selects one of four entries at each prime. We control the effect of
truncating each product by the first logarithmic moment of the union, using absolute
values only after computing the local means.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

private lemma powerset_prod (P : Finset ℕ) (f : ℕ → Prop → ℝ) :
    ∑ s ∈ P.powerset, ∏ p ∈ P, f p (p ∈ s) = ∏ p ∈ P, (f p True + f p False) := by
  rw [prod_add]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← prod_sdiff (mem_powerset.mp hs), mul_comm]
  congr 1
  · exact prod_congr rfl fun p hp ↦ by simp [hp]
  · exact prod_congr rfl fun p hp ↦ by simp [(mem_sdiff.mp hp).2]

/-- Sum of products of a four-entry table indexed by the two membership indicators. -/
public lemma powerset_pair_prod (P : Finset ℕ) (f : ℕ → Prop → Prop → ℝ) :
    (∑ s ∈ P.powerset, ∑ t ∈ P.powerset, ∏ p ∈ P, f p (p ∈ s) (p ∈ t)) =
    ∏ p ∈ P, (f p False False + (f p True False + f p False True + f p True True)) := by
  have hi (s : Finset ℕ) := powerset_prod P (fun p ↦ f p (p ∈ s))
  simp_rw [hi]
  rw [powerset_prod P (fun p a ↦ f p a True + f p a False)]
  exact prod_congr rfl fun p _ ↦ by ring

/-- The subsets whose product does not exceed `R`. -/
@[expose] public def shortSubsets (P : Finset ℕ) (R : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s ↦ ∏ p ∈ s, p ≤ R

private abbrev Table := ℕ → Prop → Prop → ℝ

private noncomputable def entry (P : Finset ℕ) (f : Table) (s t : Finset ℕ) : ℝ :=
  ∏ p ∈ P, f p (p ∈ s) (p ∈ t)

private lemma abs_total (P : Finset ℕ) (f : Table) (r : ℕ → ℝ)
    (hf : ∀ p ∈ P, |f p False False| ≤ 1)
    (hr : ∀ p ∈ P, |f p True False| + |f p False True| + |f p True True| ≤ r p) :
    ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, |entry P f s t| ≤ Real.exp (∑ p ∈ P, r p) := by
  simp only [entry, abs_prod]
  rw [powerset_pair_prod P (fun p a b ↦ |f p a b|), Real.exp_sum]
  refine prod_le_prod₀ (by intros; positivity) fun p hp ↦ ?_
  linarith [hf p hp, hr p hp, Real.add_one_le_exp (r p)]

private lemma marked_total (P : Finset ℕ) (f : Table) (r : ℕ → ℝ)
    (hf : ∀ p ∈ P, |f p False False| ≤ 1)
    (hr : ∀ p ∈ P, |f p True False| + |f p False True| + |f p True True| ≤ r p)
    {q : ℕ} (hq : q ∈ P) :
    ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, (if q ∈ s ∪ t then |entry P f s t| else 0) ≤
      r q * Real.exp (∑ p ∈ P, r p) := by
  classical
  let g : Table := fun p a b ↦ (if q = p then (if a ∨ b then 1 else 0) else 1) * |f p a b|
  have he (s t : Finset ℕ) : (if q ∈ s ∪ t then |entry P f s t| else 0) = entry P g s t := by
    simp only [entry, g, prod_mul_distrib, prod_ite_eq_of_mem _ _ _ hq, abs_prod, mem_union]
    split <;> simp
  simp_rw [he, entry]
  rw [powerset_pair_prod, Real.exp_sum, ← prod_ite_eq_of_mem P q r hq, ← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p _
    unfold g
    split_ifs <;> positivity
  intro p hp
  by_cases h : q = p
  · subst p
    simp only [g, ↓reduceIte, or_self, or_true, true_or, zero_mul, one_mul, zero_add]
    exact (hr q hq).trans (le_mul_of_one_le_right
      (le_trans (by positivity) (hr q hq)) (Real.one_le_exp (le_trans (by positivity) (hr q hq))))
  simp only [g, h, ↓reduceIte, one_mul]
  linarith [hf p hp, hr p hp, Real.add_one_le_exp (r p)]

private lemma log_cost {P : Finset ℕ} (f : Table) (r : ℕ → ℝ)
    (hf : ∀ p ∈ P, |f p False False| ≤ 1)
    (hr : ∀ p ∈ P, |f p True False| + |f p False True| + |f p True True| ≤ r p) :
    ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, (∑ p ∈ s ∪ t, Real.log p) * |entry P f s t| ≤
      (∑ p ∈ P, Real.log p * r p) * Real.exp (∑ p ∈ P, r p) := by
  have he (s t : Finset ℕ) (hs : s ⊆ P) (ht : t ⊆ P) :
      (∑ p ∈ s ∪ t, Real.log p) * |entry P f s t| =
        ∑ p ∈ P, Real.log p * (if p ∈ s ∪ t then |entry P f s t| else 0) := by
    simp_rw [mul_ite_zero, ← sum_filter]
    rw [show P.filter (· ∈ s ∪ t) = s ∪ t from filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr (union_subset hs ht)), sum_mul]
  trans ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, ∑ p ∈ P,
    Real.log p * (if p ∈ s ∪ t then |entry P f s t| else 0)
  · exact le_of_eq (sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦
      he s t (mem_powerset.mp hs) (mem_powerset.mp ht))
  simp_rw [sum_comm (s := P.powerset) (t := P)]
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  simp_rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (marked_total P f r hf hr hp) (Real.log_natCast_nonneg _)

private lemma log_failure {R : ℕ} {s t : Finset ℕ} (h : ∀ p ∈ s ∪ t, 0 < p) (hR : 1 < R)
    (hbad : ¬((∏ p ∈ s, p) ≤ R ∧ (∏ p ∈ t, p) ≤ R)) :
    Real.log R ≤ ∑ p ∈ s ∪ t, Real.log p := by
  have hm : R ≤ ∏ p ∈ s ∪ t, p := by
    by_contra! hlt
    exact hbad ⟨(prod_le_prod_of_subset_of_one_le subset_union_left
      (fun p hp _ ↦ h p hp)).trans hlt.le, (prod_le_prod_of_subset_of_one_le subset_union_right
        (fun p hp _ ↦ h p hp)).trans hlt.le⟩
  rw [← Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (h p hp).ne'), ← Nat.cast_prod]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hm)

private lemma truncation {R : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (hR : 1 < R)
    (f : Table) (r : ℕ → ℝ) (hf : ∀ p ∈ P, |f p False False| ≤ 1)
    (hr : ∀ p ∈ P, |f p True False| + |f p False True| + |f p True True| ≤ r p) :
    (∑ s ∈ P.powerset, ∑ t ∈ P.powerset, entry P f s t) -
      (∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R, entry P f s t) ≤
      (∑ p ∈ P, Real.log p * r p) * Real.exp (∑ p ∈ P, r p) / Real.log R := by
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  rw [le_div_iff₀ hl]
  refine le_trans ?_ (log_cost (P := P) f r hf hr)
  unfold shortSubsets
  have hi (b : Prop) [Decidable b] (g : Finset ℕ → ℝ) :
      (if b then ∑ t ∈ P.powerset, g t else 0) =
        ∑ t ∈ P.powerset, if b then g t else 0 := by rw [sum_ite_irrel, sum_const_zero]
  simp_rw [sum_filter, hi, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun s hs ↦ sum_le_sum fun t ht ↦ ?_
  rw [← sum_mul]
  have hu := union_subset (mem_powerset.mp hs) (mem_powerset.mp ht)
  have hn : 0 ≤ ∑ p ∈ s ∪ t, Real.log p := sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
  by_cases h : (∏ p ∈ s, p) ≤ R ∧ (∏ p ∈ t, p) ≤ R
  · simp only [ite_eq_left h.1, ite_eq_left h.2, sub_self, zero_mul]
    exact mul_nonneg hn (abs_nonneg _)
  rw [← ite_and, ite_eq_right h, sub_zero, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hl.le).trans
    (mul_le_mul_of_nonneg_right (log_failure (fun p hp ↦ hP p (hu hp)) hR h) (abs_nonneg _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Product of the two shift factors at `p`, replacing the factor on each side by one
when its membership condition is false. -/
@[expose] public noncomputable def pairFactor (p : ℕ) (A B : Finset ι) (a b : Prop)
    (x : Option ι) : ℝ :=
  (if a then shiftFactor p A x else 1) * (if b then shiftFactor p B x else 1)

/-- Mixed moment of the two subset sums cut off at product `R`, evaluated by the local
means that omit `S`. Here `A p` and `B p` are the slots active on each side at `p`. -/
@[expose] public noncomputable def truncatedMoment (P : Finset ℕ) (R : ℕ) (S : Finset ι)
    (A B : ℕ → Finset ι) : ℝ :=
  ∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R,
    ∏ p ∈ P, localMean p S (pairFactor p (A p) (B p) (p ∈ s) (p ∈ t))

private lemma tail_exp (P : Finset ℕ) (f : Table) (r d : ℕ → ℝ)
    (hb : ∀ p ∈ P, Real.exp (r p - d p) ≤
      f p False False + (f p True False + f p False True + f p True True)) :
    Real.exp (∑ p ∈ P, r p - ∑ p ∈ P, d p) ≤
      ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, entry P f s t := by
  unfold entry
  rw [powerset_pair_prod, ← sum_sub_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hb

private lemma cutoff_estimate {P : Finset ℕ} {R : ℕ} (hR : 1 < R)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ R) (f : Table) (r d : ℕ → ℝ)
    (hf : ∀ p ∈ P, |f p False False| ≤ 1)
    (hr : ∀ p ∈ P, |f p True False| + |f p False True| + |f p True True| ≤ r p + d p)
    (hb : ∀ p ∈ P, Real.exp (r p - d p) ≤
      f p False False + (f p True False + f p False True + f p True True))
    (hr' : ∀ p ∈ P, 0 ≤ r p) (hd : ∀ p ∈ P, 0 ≤ d p) (hd' : ∑ p ∈ P, d p ≤ 1 / 100) :
    let M := ∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R, entry P f s t
    let E := Real.exp (∑ p ∈ P, r p)
    M ≤ 2 * E ∧ (3 / 4 - 2 * (∑ p ∈ P, Real.log p * r p) / Real.log R) * E ≤ M := by
  let E := Real.exp (∑ p ∈ P, r p)
  have he : 0 < E := Real.exp_pos _
  have hD := sum_nonneg hd
  have hexp : Real.exp (∑ p ∈ P, (r p + d p)) ≤ 2 * E := by
    have h := Real.exp_bound_div_one_sub_of_interval hD (by linarith)
    have hd2 : Real.exp (∑ p ∈ P, d p) ≤ 2 :=
      h.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    rw [sum_add_distrib, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right hd2 he.le
  constructor
  · have hs : shortSubsets P R ⊆ P.powerset := filter_subset _ _
    refine le_trans ?_ ((abs_total P f _ hf hr).trans hexp)
    refine le_trans (sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ le_abs_self (entry P f s t)) ?_
    exact le_trans (sum_le_sum fun s _ ↦ sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ abs_nonneg (entry P f s _))) (sum_le_sum_of_subset_of_nonneg hs
        (by intros; positivity))
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have hlo : 99 / 100 * E ≤ ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, entry P f s t := by
    refine le_trans ?_ (tail_exp P f r d hb)
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(∑ p ∈ P, d p))]) he.le
  let L := ∑ p ∈ P, Real.log p * r p
  have hL : 0 ≤ L := sum_nonneg fun p hp ↦ mul_nonneg (Real.log_natCast_nonneg _) (hr' p hp)
  have hcost : ∑ p ∈ P, Real.log p * (r p + d p) ≤ L + Real.log R / 100 := by
    simp_rw [mul_add, sum_add_distrib]
    apply add_le_add_right
    refine (sum_le_sum (s := P) fun p hp ↦ mul_le_mul_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (hP p hp).1) (Nat.cast_le.mpr (hP p hp).2))
      (hd p hp)).trans ?_
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hd' hl.le]
  have ht := (truncation (fun p hp ↦ (hP p hp).1) hR f _ hf hr).trans
    (div_le_div_of_nonneg_right (mul_le_mul hcost hexp (Real.exp_pos _).le (by positivity)) hl.le)
  have heq : (L + Real.log R / 100) * (2 * E) / Real.log R =
      2 * L / Real.log R * E + E / 50 := by field_simp; ring
  rw [heq] at ht
  change (3 / 4 - 2 * L / Real.log R) * E ≤ _
  linarith only [ht, hlo, he]

/-- For `k` slots, let `S` be the set of omitted slots, with `S.card ≤ 1`. Assume `R > 1`,
`max 2 (8k) ≤ p ≤ R` for every `p ∈ P` and `∑ p ∈ P, localLoss k p ≤ 1/100`.
For any active sets `A p, B p`,
let `E` be the exponential of the sum of `jointRate p S (A p) (B p)` over `P`, and let
`L` be the sum of those rates weighted by `log p`. The moment truncated at product `R`
on both sides lies between `(3/4 - 2L / log R) E` and `2 E`. -/
public theorem truncatedMoment_bounds {P : Finset ℕ} {R : ℕ} {S : Finset ι} (A B : ℕ → Finset ι)
    (hR : 1 < R) (hP : ∀ p ∈ P, 2 ≤ p ∧ 8 * Fintype.card ι ≤ p ∧ p ≤ R)
    (hs : S.card ≤ 1) (hd : ∑ p ∈ P, localLoss (Fintype.card ι) p ≤ 1 / 100) :
    let E := Real.exp (∑ p ∈ P, jointRate p S (A p) (B p))
    let L := ∑ p ∈ P, Real.log p * jointRate p S (A p) (B p)
    truncatedMoment P R S A B ≤ 2 * E ∧
      (3 / 4 - 2 * L / Real.log R) * E ≤ truncatedMoment P R S A B := by
  let f : Table := fun p a b ↦ localMean p S (pairFactor p (A p) (B p) a b)
  have h (p : ℕ) (hp : p ∈ P) :=
    local_pair_bounds (A p) (B p) (hP p hp).1 (hP p hp).2.1 hs
  have h0 (p : ℕ) : f p False False = 1 := by simp [f, pairFactor, localMean]
  refine cutoff_estimate hR (fun p hp ↦ ⟨lt_of_lt_of_le (by decide : 0 < 2) (hP p hp).1,
    (hP p hp).2.2⟩) f (fun p ↦ jointRate p S (A p) (B p)) (localLoss (Fintype.card ι))
    (fun p _ ↦ by simp [h0]) ?_ ?_ (by intros; unfold jointRate; positivity)
    (by intros; unfold localLoss; positivity) hd
  · intro p hp
    simpa [f, localMean, pairFactor] using (h p hp).2
  · intro p hp
    rw [h0]
    simpa [f, localMean, pairFactor] using (h p hp).1

end MathlibExt.NumberTheory.PrimeClusters
