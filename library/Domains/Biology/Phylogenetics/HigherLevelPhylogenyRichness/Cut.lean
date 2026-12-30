/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.List.GetD
public import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Cylinders

/-! # Cut observations on measurable rectangles -/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped unitInterval BigOperators ENNReal Topology

noncomputable section

variable {k : ℕ} {S : Skyline k} {x₀ h : ℝ}

open Skyline

variable {xcut : ℝ} {n : ℕ}

/-- The geometric mass of a positive count, extended by zero at zero. -/
def factor (q : ℝ) (j : ℕ) := if j = 0 then 0 else (1 - q) * q ^ (j - 1)

/-- The candidate upper-tree mass on a rectangle `J` of consecutive-leaf ages: the singleton
weight at the stem divided by the `n`th power of the geometric stopping probability at the
cut, times the product of the masses of the coordinate tests restricted to ages above the cut. -/
def marginal (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ) (J : Fin (n - 1) → Set ℝ) :=
  S.tip x₀ / (1 - S.ratio xcut) ^ n * ∏ i, S.mass (J i ∩ Ioi xcut) x₀

private lemma cut_test {α : Type} [MeasurableSpace α] (x : ℝ) (l : List (α → ℝ))
    (hl : ∀ f ∈ l, Measurable f) (P : List ℝ × List ℕ → Prop)
    (hp : ∀ m : List (α → ℝ), (∀ f ∈ m, Measurable f) → ∀ v : List ℕ,
      MeasurableSet {a | P (m.map (fun f => f a), v)}) :
    MeasurableSet {a | P (cutTree x (l.map (fun f => f a)))} := by
  -- The test after cutting a tail can also depend on the ages already inspected.
  suffices he : ∀ Q : α → List ℝ × List ℕ → Prop,
      (∀ m : List (α → ℝ), (∀ f ∈ m, Measurable f) → ∀ v : List ℕ,
        MeasurableSet {a | Q a (m.map (fun f => f a), v)}) →
        MeasurableSet {a | Q a (cutTree x (l.map (fun f => f a)))} from he (fun _ => P) hp
  clear hp P
  induction l with
  | nil => exact fun _ hq => hq [] (by simp) [1]
  | cons f l ih =>
    intro Q hq
    have hf := hl f (by simp)
    apply ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)) (fun a u =>
      Q a (if x < f a then (f a :: u.1, 1 :: u.2)
        else (u.1, match u.2 with | [] => [1] | c :: cs => (c + 1) :: cs)))
    intro m hm v
    simp only [apply_ite (Q _)]
    rw [measurableSet_setOfPred]
    exact Measurable.ite (measurableSet_lt measurable_const hf)
      (measurableSet_setOfPred.mp (hq (f :: m) (List.forall_mem_cons.mpr ⟨hf, hm⟩) (1 :: v)))
      (measurableSet_setOfPred.mp (hq m hm _))

private lemma obs_meas (hS : ValidSkyline S x₀) (x : ℝ) (P : List ℝ × List ℕ → Prop)
    (hp : ∀ {α : Type} [MeasurableSpace α] (m : List (α → ℝ)),
      (∀ f ∈ m, Measurable f) → ∀ v : List ℕ, MeasurableSet {a | P (m.map (fun f => f a), v)}) :
    MeasurableSet {u | P (cutObservation S x₀ x u)} := by
  let Q : Option (List ℝ) → Prop := fun l =>
    match l with | none => P ([], []) | some r => P (cutTree x r)
  have hm : TreeTest Q := by
    intro α _ l hl
    exact cut_test x l hl P hp
  have he : {u | P (cutObservation S x₀ x u)} = {u | Q (reconstructedTree S x₀ u)} := by
    ext u
    simp only [mem_ofPred_eq, cutObservation, Q]
    cases reconstructedTree S x₀ u <;> rfl
  rw [he]
  exact (test_meas (P := Q) hS hm).preimage (measurable_const.prodMk measurable_id)

private lemma coords_meas (hS : ValidSkyline S x₀) (x : ℝ) (n : ℕ) :
    Measurable (upperCoordinates S x₀ x n) := by
  apply measurable_pi_iff.mpr
  intro i A hA
  apply obs_meas hS x (fun p => p.1.getD i.val 0 ∈ A)
  intro α _ m hm v
  by_cases hi : i.val < m.length
  · simp only [List.getD_eq_getElem _ _ (show i.val < (m.map (fun f => f _)).length by
      simpa using hi), List.getElem_map]
    exact hA.preimage (hm _ (List.getElem_mem hi))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

private lemma count_partition (hS : ValidSkyline S x₀) (xcut : ℝ) (n : ℕ)
    (A : Set (UpperTree n)) (hA : MeasurableSet A) :
    upperLaw S x₀ xcut n A = ∑' v, cladeLaw S x₀ xcut n v A := by
  let E := fun v : CladeSizes n => upperCoordinates S x₀ xcut n ⁻¹' A ∩
    {u | (cutObservation S x₀ xcut u).2 = List.ofFn v}
  have hm := coords_meas hS xcut n
  have he (v) : MeasurableSet (E v) :=
    (hA.preimage hm).inter (obs_meas hS xcut (fun p => p.2 = List.ofFn v)
      (fun _ _ v' => MeasurableSet.const (v' = List.ofFn v)))
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro v w hv
    exact disjoint_left.mpr fun _ ha hb => hv (List.ofFn_injective (ha.2.symm.trans hb.2))
  have hu : upperCoordinates S x₀ xcut n ⁻¹' A ∩
      {u | (cutObservation S x₀ xcut u).2.length = n} = ⋃ v, E v := by
    ext u
    simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    generalize (cutObservation S x₀ xcut u).2 = l
    constructor
    · rintro ⟨ha, hl⟩
      subst n
      exact ⟨l.get, ha, (List.ofFn_get l).symm⟩
    · rintro ⟨v, ha, rfl⟩
      exact ⟨ha, List.length_ofFn⟩
  rw [upperLaw, Measure.map_apply hm hA, Measure.restrict_apply (hA.preimage hm), hu,
    measure_iUnion hd he]
  apply tsum_congr
  intro v
  rw [cladeLaw, Measure.map_apply hm hA, Measure.restrict_apply (hA.preimage hm)]

lemma factor_nonneg {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (j : ℕ) : 0 ≤ factor q j := by
  unfold factor
  split
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg hq _)

private lemma factor_one {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) :
    ∑' j : ℕ, ENNReal.ofReal (factor q j) = 1 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [factor, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
    ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_mul (sub_nonneg.mpr h1.le),
    ENNReal.ofReal_pow hq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq, ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne' ENNReal.ofReal_ne_top

private lemma factor_sum {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ∑' v : CladeSizes n, ENNReal.ofReal (∏ i, factor q (v i)) = 1 := by
  induction n with
  | zero => simp [CladeSizes]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.ofReal_mul (factor_nonneg hq h1 _), ENNReal.tsum_mul_left, ih, mul_one]
    exact factor_one hq h1

private lemma cut_shape (x : ℝ) (l : List ℝ) :
    (cutTree x l).2.length = (cutTree x l).1.length + 1 ∧
    ∀ i ∈ (cutTree x l).2, 1 ≤ i := by
  induction l with
  | nil => simp [cutTree]
  | cons a l ih =>
    rw [cutTree]
    generalize cutTree x l = p at ih ⊢
    rcases p with ⟨u, _ | ⟨b, v⟩⟩
    · simp at ih
    · simp only [List.length_cons, List.forall_mem_cons] at ih
      by_cases ha : x < a <;> simpa [ha, ih.1, ih.2.1] using ih.2.2

private def fits (x : ℝ) (v : List ℕ) (J : List (Set ℝ)) (l : List ℝ) :=
  (cutTree x l).2 = v ∧ List.Forall₂ (fun t A => t ∈ A) (cutTree x l).1 J

private lemma fits_unit (x : ℝ) (l : List ℝ) : fits x [1] [] l ↔ hits [] (some l) := by
  cases l with
  | nil => simp [fits, cutTree, hits]
  | cons a l =>
    have h := cut_shape x l
    unfold fits
    rw [cutTree]
    generalize cutTree x l = p at h ⊢
    rcases p with ⟨u, _ | ⟨j, v⟩⟩
    · simp at h
    · have hj := h.2 j (by simp)
      by_cases ha : x < a <;> simp [ha, hits, Nat.one_le_iff_ne_zero.mp hj]

private lemma fits_high (x : ℝ) (v : List ℕ) (J : List (Set ℝ)) (A : Set ℝ) (a : ℝ)
    (l : List ℝ) : fits x (1 :: v) (A :: J) (a :: l) ↔ a ∈ A ∩ Ioi x ∧ fits x v J l := by
  have h := cut_shape x l
  unfold fits
  rw [cutTree]
  generalize cutTree x l = p at h ⊢
  rcases p with ⟨u, _ | ⟨j, cs⟩⟩
  · simp at h
  · have hj := h.2 j (by simp)
    by_cases ha : x < a <;>
      simp [ha, Nat.one_le_iff_ne_zero.mp hj, List.forall₂_cons, and_comm, and_left_comm]

private lemma fits_low (x : ℝ) (v : List ℕ) (J : List (Set ℝ)) (j : ℕ) (a : ℝ)
    (l : List ℝ) : fits x ((j + 2) :: v) J (a :: l) ↔ a ∈ Iic x ∧ fits x ((j + 1) :: v) J l := by
  unfold fits
  rw [cutTree]
  generalize cutTree x l = p
  rcases p with ⟨u, _ | ⟨b, cs⟩⟩ <;> by_cases ha : x < a <;>
    simp [ha, ← not_lt, and_assoc]

private lemma mass_low (hS : ValidSkyline S x₀) (hcut : 0 < xcut) (hstem : xcut < x₀) :
    S.mass (Iic xcut) x₀ = S.ratio xcut := by
  rw [← mass_univ hS hcut.le, mass, mass, indicator_univ,
    intervalIntegral.integral_of_le (hcut.trans hstem).le, intervalIntegral.integral_of_le hcut.le,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, inf_eq_right.mpr hstem.le]

private lemma add_run (x : ℝ) (v : List ℕ) (J W : List (Set ℝ))
    (hw : ∀ l, fits x (1 :: v) J l ↔ hits W (some l)) (m : ℕ) (l : List ℝ) :
    fits x ((m + 1) :: v) J l ↔ hits (List.replicate m (Iic x) ++ W) (some l) := by
  induction m generalizing l with
  | zero => simpa using hw l
  | succ m ih =>
    cases l with
    | nil => simp [fits, cutTree, hits, List.replicate_succ]
    | cons a l => rw [fits_low, ih]; simp [hits, List.replicate_succ, List.forall₂_cons]

-- Insert the low runs between the ordered upper tests. The first count is never
-- zero, including when there are no upper coordinates.
private lemma cut_word (hS : ValidSkyline S x₀) (hc : 0 < xcut) (ht : xcut < x₀)
    (n : ℕ) (v : Fin (n + 1) → ℕ) (hv : ∀ i, 1 ≤ v i) (J : Fin n → Set ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) :
    ∃ W : List (Set ℝ), (∀ A ∈ W, MeasurableSet A) ∧
      (∀ l, fits xcut (List.ofFn v) (List.ofFn J) l ↔ hits W (some l)) ∧
      boxes S W x₀ = (∏ i, S.ratio xcut ^ (v i - 1)) * ∏ i, S.mass (J i ∩ Ioi xcut) x₀ := by
  have low (m : ℕ) : ∀ A ∈ List.replicate m (Iic xcut), MeasurableSet A := by
    intro A ha
    rw [(List.mem_replicate.mp ha).2]
    exact measurableSet_Iic
  induction n with
  | zero =>
    refine ⟨List.replicate (v 0 - 1) (Iic xcut), low _, ?_, ?_⟩
    · intro l
      rw [List.ofFn_succ]
      simpa [Nat.sub_add_cancel (hv 0)] using
        add_run xcut [] [] [] (fits_unit xcut) (v 0 - 1) l
    · simp [boxes, mass_low hS hc ht]
  | succ n ih =>
    obtain ⟨W, hm, he, hw⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
      (fun i => J i.succ) (fun i => hJ i.succ)
    let W' := (J 0 ∩ Ioi xcut) :: W
    have he' (l) : fits xcut (1 :: List.ofFn (fun i : Fin (n + 1) => v i.succ))
        (List.ofFn J) l ↔ hits W' (some l) := by
      rw [List.ofFn_succ (f := J)]
      cases l with
      | nil => simp [fits, hits, W', cutTree]
      | cons a l => rw [fits_high, he]; simp [W', hits, List.forall₂_cons]
    refine ⟨List.replicate (v 0 - 1) (Iic xcut) ++ W', ?_, ?_, ?_⟩
    · intro A ha
      rcases List.mem_append.mp ha with ha | ha
      · exact low _ A ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact (hJ _).inter measurableSet_Ioi
        · exact hm _ ha
    · intro l
      rw [List.ofFn_succ]
      simpa only [Nat.sub_add_cancel (hv 0)] using add_run xcut _ _ W' he' (v 0 - 1) l
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => S.mass (J i ∩ Ioi xcut) x₀)]
      simp only [boxes, List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate, W', List.map_cons, List.prod_cons, mass_low hS hc ht] at hw ⊢
      rw [hw]
      ring

private lemma upper_iff {l : List ℝ} {J : Fin n → Set ℝ} (hl : l.length = n) :
    (∀ i, l.getD i.val 0 ∈ J i) ↔ List.Forall₂ (fun t A => t ∈ A) l (List.ofFn J) := by
  rw [List.forall₂_iff_get]
  constructor
  · intro h
    refine ⟨by simp [hl], fun i hi hj => ?_⟩
    simpa [List.getElem?_eq_getElem hi] using h ⟨i, by simpa using hj⟩
  · rintro ⟨_, h⟩ i
    have hi : i.val < l.length := by simp [hl]
    simpa [List.getElem?_eq_getElem hi] using h i.val hi (by simp)

private lemma cut_event (x : ℝ) (S : Skyline k) (t : ℝ) (n : ℕ) (v : CladeSizes (n + 1))
    (J : Fin n → Set ℝ) (W : List (Set ℝ))
    (he : ∀ l, fits x (List.ofFn v) (List.ofFn J) l ↔ hits W (some l)) :
    upperCoordinates S t x (n + 1) ⁻¹' univ.pi J ∩ {u | (cutObservation S t x u).2 = List.ofFn v} =
      {u | hits W (reconstructedTree S t u)} := by
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_univ_pi, upperCoordinates, mem_ofPred_eq,
    cutObservation]
  cases reconstructedTree S t u with
  | none => simp [hits, List.ofFn_succ]
  | some l =>
    rw [← he, fits, and_comm]
    apply and_congr_right
    intro hv
    have hl := (cut_shape x l).1
    rw [hv, List.length_ofFn] at hl
    exact upper_iff (Nat.succ.inj hl.symm)

private lemma impossible_zero (x t : ℝ) (S : Skyline k) (v : CladeSizes n)
    (i : Fin n) (hi : v i = 0) : {u | (cutObservation S t x u).2 = List.ofFn v} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hz : 0 ∈ (cutObservation S t x u).2 := by
    rw [show (cutObservation S t x u).2 = List.ofFn v from hu]
    exact List.mem_ofFn.mpr ⟨i, hi⟩
  unfold cutObservation at hz
  cases he : reconstructedTree S t u with
  | none => rw [he] at hz; exact List.not_mem_nil hz
  | some l => rw [he] at hz; exact Nat.not_succ_le_zero 0 ((cut_shape x l).2 0 hz)

private lemma clade_rect (hS : ValidSkyline S x₀) (hc : 0 < xcut) (ht : xcut < x₀)
    (hn : 1 ≤ n) (J : Fin (n - 1) → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) (v : CladeSizes n) :
    cladeLaw S x₀ xcut n v (univ.pi J) =
      ENNReal.ofReal (marginal S x₀ xcut n J * ∏ i, factor (S.ratio xcut) (v i)) := by
  have hm := coords_meas hS xcut n
  have hj := MeasurableSet.univ_pi hJ
  rw [cladeLaw, Measure.map_apply hm hj, Measure.restrict_apply (hj.preimage hm)]
  by_cases hv : ∀ i, 1 ≤ v i
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨W, hw, he, hp⟩ := cut_word hS hc ht n v hv J hJ
      rw [cut_event xcut S x₀ n v J W he, cylinder_law hS (hc.trans ht).le W hw, hp]
      have hf (i) : factor (S.ratio xcut) (v i) =
          (1 - S.ratio xcut) * S.ratio xcut ^ (v i - 1) := by
        simp [factor, Nat.one_le_iff_ne_zero.mp (hv i)]
      simp_rw [hf]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, marginal]
      have hq := sub_pos.mpr (params hS hc.le).2.2.2
      congr 1
      field_simp
      ring_nf
      rfl
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    have h0 : v i = 0 := by omega
    rw [impossible_zero xcut x₀ S v i h0, inter_empty, measure_empty,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, h0]), mul_zero, ENNReal.ofReal_zero]

lemma cut_rect (hS : ValidSkyline S x₀) (hcut : 0 < xcut) (hstem : xcut < x₀)
    (hn : 1 ≤ n) (J : Fin (n - 1) → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) :
    upperLaw S x₀ xcut n (univ.pi J) = ENNReal.ofReal (marginal S x₀ xcut n J) ∧
    ∀ v, cladeLaw S x₀ xcut n v (univ.pi J) =
      ENNReal.ofReal (marginal S x₀ xcut n J * ∏ i, factor (S.ratio xcut) (v i)) := by
  have hc := clade_rect hS hcut hstem hn J hJ
  refine ⟨?_, hc⟩
  obtain ⟨_, _, hq, hq'⟩ := params hS hcut.le
  rw [count_partition hS xcut n _ (MeasurableSet.univ_pi hJ)]
  have he (v : CladeSizes n) : cladeLaw S x₀ xcut n v (univ.pi J) =
      ENNReal.ofReal (marginal S x₀ xcut n J) *
        ENNReal.ofReal (∏ i, factor (S.ratio xcut) (v i)) := by
    rw [hc, mul_comm, ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => factor_nonneg hq hq' _)),
      mul_comm]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, factor_sum hq hq', mul_one]

end

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted
