/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Reconstruction

/-!
# Ordered depth tests and the geometric law

A birth with two surviving children splits an ordered list of tests at a unique position:
the length of the left child's list. Differentiating the proposed product of masses gives
one term for each such position, even for repeated tests. Induction on length and integral
uniqueness then identify all cylinder probabilities.
-/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped unitInterval BigOperators ENNReal Topology

noncomputable section

variable {k : ℕ} {S : Skyline k} {x₀ h : ℝ}

open Skyline

/-- A surviving tree with exactly one depth per test, in planar order. -/
def hits (L : List (Set ℝ)) : Option (List ℝ) → Prop
  | none => False
  | some l => List.Forall₂ (fun x J => x ∈ J) l L

/-- Product of the masses for an ordered list of depth tests. -/
def boxes (S : Skyline k) (L : List (Set ℝ)) (h : ℝ) :=
  (L.map fun J => S.mass J h).prod

private def z (S : Skyline k) (h : ℝ) := noiseLaw.real {u | reconstructedTree S h u = none}

private def c (S : Skyline k) (L : List (Set ℝ)) (h : ℝ) :=
  noiseLaw.real {u | hits L (reconstructedTree S h u)}

private def splits (s : ℝ) (C : List (Set ℝ) → ℝ) (L : List (Set ℝ)) :=
  ∑ i : Fin L.length, score (s ∈ L[i]) * C (L.take i) * C (L.drop (i + 1))

private lemma hits_test {L : List (Set ℝ)} (hL : ∀ J ∈ L, MeasurableSet J) : TreeTest (hits L) := by
  intro α _ l hl
  induction l generalizing L with
  | nil => exact MeasurableSet.const (hits L (some []))
  | cons f l ih =>
    cases L with
    | nil => simp [hits]
    | cons J L =>
      simp only [List.map_cons, hits, List.forall₂_cons, ofPred_and]
      exact ((hL J (by simp)).preimage (hl f (by simp))).inter
        (ih (fun A hA => hL A (List.mem_cons_of_mem _ hA))
          (fun g hg => hl g (List.mem_cons_of_mem _ hg)))

private lemma nil_test : TreeTest (· = none) := by
  intro α _ l hl
  simp

private lemma hits_split (s : ℝ) (L : List (Set ℝ)) (l r : List ℝ) :
    hits L (some (l ++ [s] ++ r)) ↔ ∃ i : Fin L.length, s ∈ L[i] ∧
      hits (L.take i.val) (some l) ∧ hits (L.drop (i.val + 1)) (some r) := by
  induction l generalizing L with
  | nil =>
    cases L with
    | nil => simp [hits]
    | cons J L =>
      simp [Fin.exists_fin_succ, hits, List.forall₂_cons, List.forall₂_nil_left_iff]
  | cons a l ih =>
    cases L with
    | nil => simp [hits]
    | cons J L =>
      simp [hits] at ih
      simp [Fin.exists_fin_succ, hits, List.forall₂_cons, List.forall₂_nil_right_iff, ih,
        and_assoc, and_left_comm, and_comm]

private lemma zero_recurrence (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    IntervalIntegrable (flux S 1 (fun s => z S s ^ 2)) volume 0 h ∧
    S.clock h * z S h = ∫ s in (0 : ℝ)..h, flux S 1 (fun t => z S t ^ 2) s := by
  have hz (s : ℝ) : (noiseLaw.prod noiseLaw).real {w | joined S s w = none} = z S s ^ 2 := by
    let T := {u | reconstructedTree S s u = none}
    have e : {w | joined S s w = none} = T ×ˢ T := by
      ext w
      simp only [joined, T, mem_ofPred_eq, mem_prod]
      cases reconstructedTree S s w.1 <;> cases reconstructedTree S s w.2 <;> simp [pruneBirth]
    rw [e, measureReal_prod_prod, sq]
    rfl
  simpa [hz, score, z] using first_event (P := (· = none)) hS hh nil_test

private lemma birth_splits (hS : ValidSkyline S x₀) (s : ℝ) (L : List (Set ℝ))
    (hL : ∀ J ∈ L, MeasurableSet J) :
    (noiseLaw.prod noiseLaw).real {w | hits L (joined S s w)} =
      2 * z S s * c S L s + splits s (fun A => c S A s) L := by
  classical
  let Z := {u | reconstructedTree S s u = none}
  let C := fun A => {u | hits A (reconstructedTree S s u)}
  let D := fun i : Fin L.length =>
    if s ∈ L[i] then C (L.take i.val) ×ˢ C (L.drop (i.val + 1)) else ∅
  have hmZ : MeasurableSet Z :=
    (test_meas (P := (· = none)) hS nil_test).preimage (measurable_const.prodMk measurable_id)
  have hmC (A) (ha : ∀ J ∈ A, MeasurableSet J) : MeasurableSet (C A) :=
    (test_meas (P := hits A) hS (hits_test ha)).preimage (measurable_const.prodMk measurable_id)
  have hmD (i) : MeasurableSet (D i) := by
    unfold D
    split
    · exact (hmC _ (fun J hJ => hL J (List.mem_of_mem_take hJ))).prod
        (hmC _ (fun J hJ => hL J (List.mem_of_mem_drop hJ)))
    · exact MeasurableSet.empty
  have hmem (w) (i) : w ∈ D i ↔ s ∈ L[i] ∧ w.1 ∈ C (L.take i.val) ∧
      w.2 ∈ C (L.drop (i.val + 1)) := by
    simp [D]
  have hall : {w | hits L (joined S s w)} =
      (Z ×ˢ C L ∪ C L ×ˢ Z) ∪ ⋃ i, D i := by
    ext w
    simp only [mem_ofPred_eq, joined, mem_union, mem_iUnion, hmem, mem_prod, Z, C]
    cases reconstructedTree S s w.1 <;> cases reconstructedTree S s w.2 <;>
      simp [pruneBirth, show ∀ A, ¬ hits A none from fun _ => id]
    simpa using hits_split s L _ _
  have hz (u A) (hu : u ∈ Z) (ha : u ∈ C A) : False := by
    change hits _ _ at ha
    rw [show reconstructedTree S s u = none from hu] at ha
    exact ha
  have d₁ : Disjoint (Z ×ˢ C L) (C L ×ˢ Z) :=
    disjoint_left.mpr fun _ h h' => hz _ _ h.1 h'.1
  have d₂ : Disjoint (Z ×ˢ C L ∪ C L ×ˢ Z) (⋃ i, D i) := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw'
    obtain ⟨_, hl, hr⟩ := (hmem w i).mp hi
    exact hw.elim (fun a => hz _ _ a.1 hl) (fun a => hz _ _ a.2 hr)
  have hlen (w) (i : Fin L.length) (hi : w ∈ D i) :
      speciesCount (reconstructedTree S s w.1) = i.val + 1 := by
    have hl := ((hmem w i).mp hi).2.1
    change hits _ _ at hl
    cases he : reconstructedTree S s w.1 with
    | none => rw [he] at hl; exact False.elim hl
    | some l =>
      rw [he, hits] at hl
      simp [speciesCount, hl.length_eq]
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact disjoint_left.mpr fun w hi hj =>
      hij (Fin.ext (Nat.succ.inj ((hlen w i hi).symm.trans (hlen w j hj))))
  rw [hall, measureReal_union d₂ (MeasurableSet.iUnion hmD), measureReal_union d₁
    ((hmC L hL).prod hmZ), measureReal_prod_prod, measureReal_prod_prod,
    measureReal_iUnion_fintype hd hmD]
  congr 1
  · change z S s * c S L s + c S L s * z S s = _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s ∈ L[i.val] <;> simp [D, hi, score, measureReal_prod_prod, C, c]

private lemma cylinder_recurrence (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (L : List (Set ℝ))
    (hL : ∀ J ∈ L, MeasurableSet J) :
    let B := fun s => 2 * z S s * c S L s + splits s (fun A => c S A s) L
    IntervalIntegrable (flux S 0 B) volume 0 h ∧
    S.clock h * c S L h = score (L = []) + ∫ s in (0 : ℝ)..h, flux S 0 B s := by
  have he : hits L (some []) = (L = []) := propext List.forall₂_nil_left_iff
  have hz : score (hits L none) = 0 := by simp [hits, score]
  simpa only [he, hz, fun s => birth_splits hS s L hL, c] using
    first_event (P := hits L) hS hh (hits_test hL)

private lemma splits_cons (s : ℝ) (J : Set ℝ) (L : List (Set ℝ)) (S : Skyline k) :
    let C := fun A => S.tip s * boxes S A s
    splits s C (J :: L) = score (s ∈ J) * S.tip s * C L + S.mass J s * splits s C L := by
  dsimp only [splits, List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp [boxes]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [boxes]
    ring

private lemma box_deriv (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (L : List (Set ℝ))
    (hL : ∀ J ∈ L, MeasurableSet J) :
    Evolves h (fun s => S.clock s * (S.tip s * boxes S L s))
      (flux S 0 fun s => 2 * S.pZero s * (S.tip s * boxes S L s) +
        splits s (fun A => S.tip s * boxes S A s) L) := by
  induction L with
  | nil =>
    unfold flux
    simpa [boxes, splits, mul_assoc] using tip_evolves hS hh
  | cons J L ih =>
    specialize ih (fun A ha => hL A (List.mem_cons_of_mem _ ha))
    have hj := mass_evolves hS hh (hL J (by simp))
    have e : (fun s => S.clock s * (S.tip s * boxes S (J :: L) s)) =
        fun s => S.mass J s * (S.clock s * (S.tip s * boxes S L s)) := by
      ext s
      simp [boxes]
      ring
    rw [e]
    refine ⟨hj.1.mul ih.1, ?_⟩
    filter_upwards [hj.2, ih.2] with s hs ht hs'
    have hid : J.indicator S.weight s = score (s ∈ J) * (rateAt S S.birth s * S.tip s) := by
      by_cases hmem : s ∈ J <;> simp [hmem, score, weight]
    convert (hs hs').mul (ht hs') using 1
    rw [flux, splits_cons s J L S]
    simp only [flux, hid, boxes, List.map_cons, List.prod_cons]
    ring

private lemma error_bound {b M a u v w F G : ℝ} (hb : 0 ≤ b) (hb' : b ≤ M)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (he : F - G = b * a * (w * u - w * v)) :
    |F - G| ≤ M * 2 * |w * u - w * v| := by
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hb ha)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hb' ha' ha (hb.trans hb')) (abs_nonneg _)

private lemma zero_law (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : z S h = S.pZero h := by
  obtain ⟨M, hM, hb⟩ := rate_bounds hS
  apply mul_left_cancel₀ (show S.clock h ≠ 0 from (exp_pos _).ne')
  refine evolves_unique (X := fun t => S.clock t * z S t) hh (mul_nonneg hM zero_le_two)
    (pZero_evolves hS hh) (zero_recurrence hS hh).1 ?_ ?_
  · intro t ht
    simpa [pZero, growth, scale] using (zero_recurrence hS ht.1).2
  · intro s hs
    obtain ⟨hb₀, hd, hb'⟩ := hb s
    obtain ⟨hp, hp', _⟩ := params hS hs.1
    have hz : 0 ≤ z S s := measureReal_nonneg
    have hz' : z S s ≤ 1 := measureReal_le_one
    apply error_bound hb₀.le (show rateAt S S.birth s ≤ M by linarith)
      (add_nonneg hz hp) (by linarith)
    unfold flux
    ring

private lemma c_law (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (L : List (Set ℝ))
    (hL : ∀ J ∈ L, MeasurableSet J) : c S L h = S.tip h * boxes S L h := by
  obtain ⟨M, hM, hb⟩ := rate_bounds hS
  induction L using WellFounded.induction (measure List.length).wf generalizing h with
  | h L ih =>
    apply mul_left_cancel₀ (show S.clock h ≠ 0 from (exp_pos _).ne')
    refine evolves_unique (X := fun t => S.clock t * c S L t) hh (mul_nonneg hM zero_le_two)
      (box_deriv hS hh L hL) (cylinder_recurrence hS hh L hL).1 ?_ ?_
    · intro t ht
      have he : S.clock 0 * (S.tip 0 * boxes S L 0) = score (L = []) := by
        cases L <;> simp [score, clock, eventHazard, boxes, mass, tip, ratio, pZero, growth, scale]
      rw [he]
      exact (cylinder_recurrence hS ht.1 L hL).2
    · intro s hs
      have split_eq : splits s (fun A => c S A s) L =
          splits s (fun A => S.tip s * boxes S A s) L := by
        unfold splits
        refine Finset.sum_congr rfl fun i _ => ?_
        have ht : (L.take i.val).length < L.length := by
          rw [List.length_take_of_le i.isLt.le]; exact i.isLt
        have hd : (L.drop (i.val + 1)).length < L.length := by rw [List.length_drop]; omega
        dsimp only
        rw [ih _ ht hs.1 (fun J hj => hL _ (List.mem_of_mem_take hj)),
          ih _ hd hs.1 (fun J hj => hL _ (List.mem_of_mem_drop hj))]
      obtain ⟨hb₀, hd, hb'⟩ := hb s
      obtain ⟨hp, hp', _⟩ := params hS hs.1
      apply error_bound hb₀.le (show rateAt S S.birth s ≤ M by linarith)
        (mul_nonneg zero_le_two hp) (by linarith)
      dsimp only [flux]
      rw [zero_law hS hs.1, split_eq]
      ring

lemma cylinder_law (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (L : List (Set ℝ))
    (hL : ∀ J ∈ L, MeasurableSet J) :
    noiseLaw {u | hits L (reconstructedTree S h u)} = ENNReal.ofReal (S.tip h * boxes S L h) := by
  rw [← c_law hS hh L hL, c, ofReal_measureReal]

lemma count_law (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    noiseLaw {u | speciesCount (reconstructedTree S h u) = 0} = ENNReal.ofReal (S.pZero h) ∧
    (∀ j : ℕ, 1 ≤ j → noiseLaw {u | speciesCount (reconstructedTree S h u) = j} =
      ENNReal.ofReal (S.tip h * S.ratio h ^ (j - 1))) ∧
    (∀ j : ℕ, 1 ≤ j → (survivingLineageLaw S h) {u | speciesCount (reconstructedTree S h u) = j} =
      ENNReal.ofReal ((1 - S.ratio h) * S.ratio h ^ (j - 1))) := by
  let T := fun u => speciesCount (reconstructedTree S h u)
  let Z := {u | reconstructedTree S h u = none}
  have hz : noiseLaw Z = ENNReal.ofReal (S.pZero h) := by
    rw [← zero_law hS hh]
    exact (ofReal_measureReal (μ := noiseLaw) (s := Z)).symm
  have hz' : {u | T u = 0} = Z := by
    ext u
    simp only [T, Z, mem_ofPred_eq]
    cases reconstructedTree S h u <;> simp [speciesCount]
  have hc (j : ℕ) (hj : 1 ≤ j) : noiseLaw {u | T u = j} =
      ENNReal.ofReal (S.tip h * S.ratio h ^ (j - 1)) := by
    let L := List.replicate (j - 1) (univ : Set ℝ)
    have hL : ∀ J ∈ L, MeasurableSet J := by
      intro J hJ
      rw [(List.mem_replicate.mp hJ).2]
      exact MeasurableSet.univ
    have he : {u | T u = j} = {u | hits L (reconstructedTree S h u)} := by
      ext u
      simp only [T, mem_ofPred_eq]
      cases reconstructedTree S h u with
      | none => simp [speciesCount, hits]; omega
      | some l =>
        simp [speciesCount, hits, List.forall₂_iff_get, L]
        omega
    rw [he, cylinder_law hS hh L hL]
    simp [boxes, L, mass_univ hS hh]
  refine ⟨hz' ▸ ?_, hc, ?_⟩
  · exact hz
  intro j hj
  have hm : MeasurableSet Z := (test_meas (P := (· = none)) hS nil_test).preimage
    (measurable_const.prodMk measurable_id)
  have e : {u | 1 ≤ T u} = Zᶜ := by
    rw [← hz']
    ext u
    exact Nat.one_le_iff_ne_zero
  have hi : Zᶜ ∩ {u | T u = j} = {u | T u = j} := by
    rw [← e]
    exact inter_eq_self_of_subset_right fun u (hu : T u = j) => show 1 ≤ T u by rwa [hu]
  change (cond noiseLaw {u | 1 ≤ T u}) {u | T u = j} = _
  rw [e, cond_apply hm.compl, hi, prob_compl_eq_one_sub hm, hz, hc j hj, tip, mul_assoc]
  obtain ⟨hp, hp', _⟩ := params hS hh
  have hp0 := sub_pos.mpr hp'
  rw [ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]

end

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted
