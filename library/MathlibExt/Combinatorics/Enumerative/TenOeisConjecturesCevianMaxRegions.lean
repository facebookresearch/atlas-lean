/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Enumerative.ArithProgCountDivisorSummatory
public import MathlibExt.Combinatorics.Enumerative.CeilCotSingleton
public import MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity
public import MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio
public import MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo
public import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour
public import MathlibExt.NumberTheory.Digits.DecimalDigitInsertion
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersectionsDiag

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The maximum number of regions cut by cevians

`MetaMathlibExt.cevian_max_regions` counts the maximum number of connected components
of a triangle's interior after deleting a fixed number of cevians. Logarithms of
barycentric coordinate ratios send the cevians to three families of parallel lines.

Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 14.
-/

namespace MetaMathlibExt

open Set

section Chambers

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def cutFree (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι) : Set E :=
  {x | ∀ i ∈ s, f i x ≠ t i}

private noncomputable def code (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι)
    (x : E) : Finset ι := by
  classical
  exact s.filter fun i => f i x < t i

private noncomputable def patterns (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι)
    (U : Set E) : Finset (Finset ι) := by
  classical
  exact s.powerset.filter fun a => ∃ x ∈ U, code f t s x = a

private theorem mem_code {f : ι → E →L[ℝ] ℝ} {t : ι → ℝ} {s : Finset ι} {x : E}
    {i : ι} : i ∈ code f t s x ↔ i ∈ s ∧ f i x < t i := by
  classical
  exact Finset.mem_filter

private theorem code_eq_iff {f : ι → E →L[ℝ] ℝ} {t : ι → ℝ} {s : Finset ι} {x y : E} :
    code f t s x = code f t s y ↔ ∀ i ∈ s, (f i x < t i ↔ f i y < t i) := by
  constructor
  · intro h i hi
    simpa only [mem_code, hi, true_and] using Finset.ext_iff.mp h i
  · intro h
    ext i
    simp only [mem_code]
    exact and_congr_right (h i)

private theorem mem_patterns {f : ι → E →L[ℝ] ℝ} {t : ι → ℝ} {s : Finset ι} {U : Set E}
    {a : Finset ι} : a ∈ patterns f t s U ↔ ∃ x ∈ U, code f t s x = a := by
  classical
  simp only [patterns, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun ⟨x, hx, h⟩ => ⟨h ▸ fun _ hi => (mem_code.mp hi).1, x, hx, h⟩⟩

private theorem patterns_card_range (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι)
    (U : Set E) :
    (patterns f t s U).card = Nat.card (range fun x : U => code f t s x.1) := by
  have h : (↑(patterns f t s U) : Set (Finset ι)) =
      range (fun x : U => code f t s x.1) := by
    ext a
    rw [Finset.mem_coe, mem_patterns, mem_range]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x, x.prop, he⟩⟩
  rw [← h]
  change _ = Nat.card ↥(patterns f t s U)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem cell_eq (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι) (x : E) :
    {y | y ∈ cutFree f t s ∧ code f t s y = code f t s x} =
      ⋂ i ∈ s, if f i x < t i then {y | f i y < t i} else {y | t i < f i y} := by
  ext y
  simp only [mem_ofPred_eq, mem_iInter, code_eq_iff, cutFree]
  constructor
  · intro ⟨hy, hc⟩ i hi
    by_cases hxi : f i x < t i
    · simpa only [ite_eq_left hxi, mem_ofPred_eq] using (hc i hi).mpr hxi
    · rw [ite_eq_right hxi, mem_ofPred_eq]
      exact lt_of_le_of_ne (le_of_not_gt (mt (hc i hi).mp hxi)) (Ne.symm (hy i hi))
  · intro hy
    constructor
    · intro i hi
      specialize hy i hi
      by_cases hxi : f i x < t i
      · exact (by simpa only [ite_eq_left hxi, mem_ofPred_eq] using hy : f i y < t i).ne
      · exact (by simpa only [ite_eq_right hxi, mem_ofPred_eq] using hy : t i < f i y).ne'
    · intro i hi
      specialize hy i hi
      by_cases hxi : f i x < t i
      · exact iff_of_true (by simpa only [ite_eq_left hxi, mem_ofPred_eq] using hy) hxi
      · have hiy : t i < f i y := by simpa only [ite_eq_right hxi, mem_ofPred_eq] using hy
        exact iff_of_false (not_lt_of_gt hiy) hxi

private theorem cell_convex (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s a : Finset ι) :
    Convex ℝ {x | x ∈ cutFree f t s ∧ code f t s x = a} := by
  classical
  by_cases h : ∃ x ∈ cutFree f t s, code f t s x = a
  · obtain ⟨x, _, rfl⟩ := h
    rw [cell_eq]
    refine convex_iInter fun i => convex_iInter fun _ => ?_
    split
    · exact convex_halfSpace_lt (f i).toLinearMap.isLinear (t i)
    · exact convex_halfSpace_gt (f i).toLinearMap.isLinear (t i)
  · have he : {x | x ∈ cutFree f t s ∧ code f t s x = a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx.1, hx.2⟩
    rw [he]
    exact convex_empty

private theorem cell_open (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι) (x : E) :
    IsOpen {y | y ∈ cutFree f t s ∧ code f t s y = code f t s x} := by
  rw [cell_eq]
  refine isOpen_biInter_finset fun i _ => ?_
  split
  · exact isOpen_lt (f i).continuous continuous_const
  · exact isOpen_lt continuous_const (f i).continuous

private theorem card_range_eq_of_code_eq {α β γ : Type*} (f : α → β) (g : α → γ)
    (h : ∀ x y, f x = f y ↔ g x = g y) : Nat.card (range f) = Nat.card (range g) := by
  classical
  let F : range f → range g := fun b => ⟨g b.prop.choose, mem_range_self _⟩
  apply Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro x y hxy
    apply Subtype.ext
    exact x.prop.choose_spec.symm.trans
      (((h _ _).mpr (congrArg Subtype.val hxy)).trans y.prop.choose_spec)
  · rintro ⟨_, a, rfl⟩
    refine ⟨⟨f a, mem_range_self _⟩, Subtype.ext ?_⟩
    exact (h _ _).mp (Exists.choose_spec (mem_range_self (f := f) a))

private theorem components_card (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι) :
    Nat.card (ConnectedComponents ↥(cutFree f t s)) =
      (patterns f t s (cutFree f t s)).card := by
  let q := ConnectedComponents.mk (α := ↥(cutFree f t s))
  rw [patterns_card_range, ← Nat.card_congr
    (Equiv.ofBijective (fun x : range q => x.1)
      ⟨Subtype.val_injective, fun c => ⟨⟨c, ConnectedComponents.surjective_coe c⟩, rfl⟩⟩)]
  apply card_range_eq_of_code_eq
  intro x y
  change (ConnectedComponents.mk x = ConnectedComponents.mk y) ↔ _
  rw [eq_comm, ConnectedComponents.coe_eq_coe', code_eq_iff]
  constructor
  · intro hy i hi
    let g : ↥(cutFree f t s) → ℝ := fun z => f i z.1
    have hgc : Continuous g := (f i).continuous.comp continuous_subtype_val
    have hpre := (@isPreconnected_connectedComponent _ _ x).image g hgc.continuousOn
    have hx' : g x ∈ g '' connectedComponent x := mem_image_of_mem _ mem_connectedComponent
    have hy' : g y ∈ g '' connectedComponent x := mem_image_of_mem _ hy
    have hnot : t i ∉ g '' connectedComponent x := by
      rintro ⟨z, _, hz⟩
      exact z.prop i hi hz
    have hc := hpre.ordConnected
    change g x < t i ↔ g y < t i
    constructor
    · intro hl
      exact not_le.mp fun hn => hnot (hc.out hx' hy' ⟨hl.le, hn⟩)
    · intro hl
      exact not_le.mp fun hn => hnot (hc.out hy' hx' ⟨hl.le, hn⟩)
  · intro h
    let U : Set E := {z | z ∈ cutFree f t s ∧ code f t s z = code f t s x.1}
    have hU : IsPreconnected (Subtype.val ⁻¹' U : Set ↥(cutFree f t s)) := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr]
      · exact (cell_convex f t s _).isPreconnected
      · exact fun z hz => hz.1
    exact hU.subset_connectedComponent ⟨x.prop, rfl⟩
      ⟨y.prop, code_eq_iff.mpr fun i hi => (h i hi).symm⟩

private theorem cutFree_insert (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι) (i : ι)
    [DecidableEq ι] :
    cutFree f t (insert i s) = cutFree f t s ∩ {x | f i x ≠ t i} := by
  ext x
  simp [cutFree, and_comm]

private theorem cell_crosses {f : ι → E →L[ℝ] ℝ} {t : ι → ℝ} {s : Finset ι} {i : ι}
    (v : E) (hv : f i v = 1) {x : E} (hx : x ∈ cutFree f t s) (he : f i x = t i) :
    ∃ a ∈ cutFree f t s, ∃ b ∈ cutFree f t s,
      code f t s a = code f t s x ∧ code f t s b = code f t s x ∧
      f i a < t i ∧ t i < f i b := by
  let U : Set E := {y | y ∈ cutFree f t s ∧ code f t s y = code f t s x}
  let g : ℝ → E := fun r => x + r • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (g ⁻¹' U) := (cell_open f t s x).preimage hg
  have h0 : (0 : ℝ) ∈ g ⁻¹' U := by
    simpa [g, U] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hpos : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨ha, hca⟩ := hball hneg
  obtain ⟨hb, hcb⟩ := hball hpos
  refine ⟨g (-(ε / 2)), ha, g (ε / 2), hb, hca, hcb, ?_, ?_⟩ <;>
    simp [g, map_add, map_smul, he, hv] <;> linarith

private theorem patterns_insert (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) (s : Finset ι)
    (i : ι) [DecidableEq ι] (hi : i ∉ s) (v : E) (hv : f i v = 1) :
    (patterns f t (insert i s) (cutFree f t (insert i s))).card =
      (patterns f t s (cutFree f t s)).card +
        (patterns f t s (cutFree f t s ∩ {x | f i x = t i})).card := by
  classical
  let U := cutFree f t s
  let L := patterns f t s (U ∩ {x | f i x < t i})
  let R := patterns f t s (U ∩ {x | t i < f i x})
  have hmiss {a : Finset ι} (ha : a ∈ patterns f t s U) : i ∉ a := by
    obtain ⟨x, _, rfl⟩ := mem_patterns.mp ha
    exact fun h => hi (mem_code.mp h).1
  have hcode (x : E) : code f t (insert i s) x =
      if f i x < t i then insert i (code f t s x) else code f t s x := by
    ext j
    by_cases h : f i x < t i
    · by_cases hji : j = i
      · subst j
        simp [mem_code, h]
      · simp [mem_code, h, hji]
    · by_cases hji : j = i
      · subst j
        simp [mem_code, h]
      · simp [mem_code, h, hji]
  have hLR : patterns f t (insert i s) (cutFree f t (insert i s)) =
      L.image (insert i) ∪ R := by
    ext a
    simp only [Finset.mem_union, Finset.mem_image, mem_patterns, cutFree_insert, mem_inter_iff,
      mem_ofPred_eq, hcode, L, R, U]
    constructor
    · rintro ⟨x, ⟨hx, hn⟩, he⟩
      rcases lt_or_gt_of_ne hn with hl | hr
      · exact Or.inl ⟨_, ⟨x, ⟨hx, hl⟩, rfl⟩, by simpa [hl] using he⟩
      · exact Or.inr ⟨x, ⟨hx, hr⟩, by simpa [hr.not_gt] using he⟩
    · rintro (⟨_, ⟨x, ⟨hx, hl⟩, rfl⟩, he⟩ | ⟨x, ⟨hx, hr⟩, he⟩)
      · exact ⟨x, ⟨hx, hl.ne⟩, by simpa [hl] using he⟩
      · exact ⟨x, ⟨hx, hr.ne'⟩, by simpa [hr.not_gt] using he⟩
  have hR {a : Finset ι} (ha : a ∈ R) : i ∉ a := by
    obtain ⟨x, hx, h⟩ := mem_patterns.mp ha
    exact hmiss (mem_patterns.mpr ⟨x, hx.1, h⟩)
  have hL {a : Finset ι} (ha : a ∈ L) : i ∉ a := by
    obtain ⟨x, hx, h⟩ := mem_patterns.mp ha
    exact hmiss (mem_patterns.mpr ⟨x, hx.1, h⟩)
  have hdis : Disjoint (L.image (insert i)) R := by
    refine Finset.disjoint_left.mpr fun a ha => ?_
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun hb => hR hb (Finset.mem_insert_self _ _)
  have himage : (L.image (insert i)).card = L.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    simpa [Finset.erase_insert, hL ha, hL hb] using congrArg (fun u : Finset ι => u.erase i) he
  have hunion : L ∪ R = patterns f t s U := by
    ext a
    simp only [Finset.mem_union, mem_patterns, L, R]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;> exact ⟨x, hx.1, h⟩
    · rintro ⟨x, hx, rfl⟩
      rcases lt_trichotomy (f i x) (t i) with hl | he | hr
      · exact Or.inl ⟨x, ⟨hx, hl⟩, rfl⟩
      · obtain ⟨a, ha, _, _, hca, _, hl, _⟩ := cell_crosses v hv hx he
        exact Or.inl ⟨a, ⟨ha, hl⟩, hca⟩
      · exact Or.inr ⟨x, ⟨hx, hr⟩, rfl⟩
  have hinter : L ∩ R = patterns f t s (U ∩ {x | f i x = t i}) := by
    ext a
    simp only [Finset.mem_inter, mem_patterns, L, R]
    constructor
    · rintro ⟨⟨x, hx, hxa⟩, y, hy, hya⟩
      let V : Set E := {z | z ∈ U ∧ code f t s z = a}
      have hpre : IsPreconnected (f i '' V) :=
        (cell_convex f t s a).isPreconnected.image _ (f i).continuous.continuousOn
      have hmem := hpre.ordConnected.out (mem_image_of_mem (f i) (show x ∈ V from ⟨hx.1, hxa⟩))
        (mem_image_of_mem (f i) (show y ∈ V from ⟨hy.1, hya⟩))
      obtain ⟨z, hz, he⟩ := hmem (show t i ∈ Icc (f i x) (f i y) from ⟨hx.2.le, hy.2.le⟩)
      exact ⟨z, ⟨hz.1, he⟩, hz.2⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, b, hb, hca, hcb, hl, hr⟩ := cell_crosses v hv hx.1 hx.2
      exact ⟨⟨a, ⟨ha, hl⟩, hca⟩, b, ⟨hb, hr⟩, hcb⟩
  rw [hLR, Finset.card_union_of_disjoint hdis, himage, ← hunion, ← hinter]
  exact (Finset.card_union_add_card_inter L R).symm

private theorem patterns_empty (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ) :
    patterns f t ∅ (cutFree f t ∅) = {∅} := by
  classical
  have hc (x : E) : code f t ∅ x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun i hi => Finset.notMem_empty i (mem_code.mp hi).1
  ext a
  simp only [mem_patterns, Finset.mem_singleton, hc]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp [cutFree], h.symm⟩⟩

private abbrev realId : ℝ → ℝ →L[ℝ] ℝ := fun _ => ContinuousLinearMap.id ℝ ℝ

private theorem real_patterns (s : Finset ℝ) :
    (patterns realId id s (cutFree realId id s)).card = s.card + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [patterns_empty]
  | insert r s hr ih =>
    rw [patterns_insert realId id s r hr 1 rfl, ih, Finset.card_insert_of_notMem hr]
    have h : patterns realId id s (cutFree realId id s ∩ {x | realId r x = id r}) =
        {code realId id s r} := by
      ext a
      simp only [mem_patterns, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton]
      change (∃ x, (x ∈ cutFree realId id s ∧ x = r) ∧ code realId id s x = a) ↔ _
      have hf : r ∈ cutFree realId id s := by
        intro i hi he
        change r = i at he
        exact hr (he ▸ hi)
      simp [hf, eq_comm]
    rw [h, Finset.card_singleton]

end Chambers

section Plane

private abbrev Plane := ℝ × ℝ

private noncomputable def direction (i : Fin 3) : Plane →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ,
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ] i

@[simp] private theorem direction_zero (p : Plane) : direction 0 p = p.1 := rfl

@[simp] private theorem direction_one (p : Plane) : direction 1 p = p.2 := rfl

@[simp] private theorem direction_two (p : Plane) : direction 2 p = p.1 + p.2 := rfl

private noncomputable abbrev lineFun (i : Fin 3 × ℝ) : Plane →L[ℝ] ℝ := direction i.1

private noncomputable def marks (X Y Z : Finset ℝ) : Finset (Fin 3 × ℝ) := by
  classical
  exact (X.image fun x => (0, x)) ∪ (Y.image fun y => (1, y)) ∪ (Z.image fun z => (2, z))

private theorem mem_marks {X Y Z : Finset ℝ} {i : Fin 3} {r : ℝ} :
    (i, r) ∈ marks X Y Z ↔
      (i = 0 ∧ r ∈ X) ∨ (i = 1 ∧ r ∈ Y) ∨ (i = 2 ∧ r ∈ Z) := by
  classical
  simp only [marks, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  fin_cases i <;> simp

private theorem marks_insert_zero (X Y Z : Finset ℝ) (r : ℝ) [DecidableEq ℝ] :
    marks (insert r X) Y Z = insert (0, r) (marks X Y Z) := by
  classical
  ext ⟨i, v⟩
  fin_cases i <;> simp [mem_marks]

private theorem marks_insert_one (X Y Z : Finset ℝ) (r : ℝ) [DecidableEq ℝ] :
    marks X (insert r Y) Z = insert (1, r) (marks X Y Z) := by
  classical
  ext ⟨i, v⟩
  fin_cases i <;> simp [mem_marks, or_comm]

private theorem marks_insert_two (X Y Z : Finset ℝ) (r : ℝ) [DecidableEq ℝ] :
    marks X Y (insert r Z) = insert (2, r) (marks X Y Z) := by
  classical
  ext ⟨i, v⟩
  fin_cases i <;> simp [mem_marks, or_comm]

private noncomputable abbrev planeFree (s : Finset (Fin 3 × ℝ)) : Set Plane :=
  cutFree lineFun Prod.snd s

private noncomputable abbrev planeCount (X Y Z : Finset ℝ) : ℕ :=
  let s := marks X Y Z
  (patterns lineFun Prod.snd s (planeFree s)).card

private theorem mem_planeFree {X Y Z : Finset ℝ} {p : Plane} :
    p ∈ planeFree (marks X Y Z) ↔ p.1 ∉ X ∧ p.2 ∉ Y ∧ p.1 + p.2 ∉ Z := by
  constructor
  · intro h
    exact ⟨fun hx => h (0, p.1) (mem_marks.mpr (Or.inl ⟨rfl, hx⟩)) rfl,
      fun hy => h (1, p.2) (mem_marks.mpr (Or.inr (Or.inl ⟨rfl, hy⟩))) rfl,
      fun hz => h (2, p.1 + p.2) (mem_marks.mpr (Or.inr (Or.inr ⟨rfl, hz⟩))) rfl⟩
  · rintro ⟨hx, hy, hz⟩ ⟨i, r⟩ hi
    rcases mem_marks.mp hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · intro he
      change p.1 = r at he
      exact hx (he.symm ▸ h)
    · intro he
      change p.2 = r at he
      exact hy (he.symm ▸ h)
    · intro he
      change p.1 + p.2 = r at he
      exact hz (he.symm ▸ h)

private theorem plane_code_eq {X Y Z : Finset ℝ} {p q : Plane} :
    code lineFun Prod.snd (marks X Y Z) p = code lineFun Prod.snd (marks X Y Z) q ↔
      (∀ r ∈ X, p.1 < r ↔ q.1 < r) ∧ (∀ r ∈ Y, p.2 < r ↔ q.2 < r) ∧
        (∀ r ∈ Z, p.1 + p.2 < r ↔ q.1 + q.2 < r) := by
  rw [code_eq_iff]
  constructor
  · exact fun h => ⟨fun r hr => h (0, r) (mem_marks.mpr (Or.inl ⟨rfl, hr⟩)),
      fun r hr => h (1, r) (mem_marks.mpr (Or.inr (Or.inl ⟨rfl, hr⟩))),
      fun r hr => h (2, r) (mem_marks.mpr (Or.inr (Or.inr ⟨rfl, hr⟩)))⟩
  · rintro ⟨hX, hY, hZ⟩ ⟨i, r⟩ hr
    rcases mem_marks.mp hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hX r h
    · exact hY r h
    · exact hZ r h

private theorem plane_section (s : Finset (Fin 3 × ℝ)) (U : Set Plane) (R : Finset ℝ)
    (p : ℝ → Plane) (hp : ∀ x, p x ∈ U ↔ x ∈ cutFree realId id R)
    (hsurj : ∀ z ∈ U, ∃ x, p x = z)
    (hcode : ∀ x y : ↥(cutFree realId id R),
      code lineFun Prod.snd s (p x) = code lineFun Prod.snd s (p y) ↔
        code realId id R x = code realId id R y) :
    (patterns lineFun Prod.snd s U).card = R.card + 1 := by
  let P : ↥(cutFree realId id R) → U := fun x => ⟨p x, (hp x).mpr x.prop⟩
  have hP : Function.Surjective P := by
    intro z
    obtain ⟨x, hx⟩ := hsurj z z.prop
    exact ⟨⟨x, (hp x).mp (hx.symm ▸ z.prop)⟩, Subtype.ext hx⟩
  rw [patterns_card_range, ← hP.range_comp (fun z : U => code lineFun Prod.snd s z.1)]
  change Nat.card (range (fun x : ↥(cutFree realId id R) => code lineFun Prod.snd s (p x))) = _
  rw [card_range_eq_of_code_eq _ _ hcode, ← patterns_card_range, real_patterns]

private theorem realCut_iff {R : Finset ℝ} {x : ℝ} :
    x ∈ cutFree realId id R ↔ x ∉ R := by
  constructor
  · intro h hx
    exact h x hx rfl
  · intro h v hv he
    change x = v at he
    exact h (he.symm ▸ hv)

private theorem planeCount_insert_zero (X : Finset ℝ) (r : ℝ) [DecidableEq ℝ]
    (hr : r ∉ X) :
    planeCount (insert r X) ∅ ∅ = planeCount X ∅ ∅ + 1 := by
  classical
  unfold planeCount
  rw [marks_insert_zero, patterns_insert lineFun Prod.snd (marks X ∅ ∅) (0, r)
    (by simpa [mem_marks] using hr) (1, 0) (by simp [lineFun])]
  congr 1
  apply plane_section _ _ ∅ (fun x => (r, x))
  · intro x
    simp [realCut_iff, mem_planeFree, hr, lineFun]
  · rintro ⟨x, y⟩ ⟨_, h⟩
    exact ⟨y, Prod.ext h.symm rfl⟩
  · intro x y
    rw [plane_code_eq, code_eq_iff]
    simp

private theorem planeCount_insert_one (X Y : Finset ℝ) (r : ℝ) [DecidableEq ℝ]
    (hr : r ∉ Y) :
    planeCount X (insert r Y) ∅ = planeCount X Y ∅ + (X.card + 1) := by
  classical
  unfold planeCount
  rw [marks_insert_one, patterns_insert lineFun Prod.snd (marks X Y ∅) (1, r)
    (by simpa [mem_marks] using hr) (0, 1) (by simp [lineFun])]
  congr 1
  apply plane_section _ _ X (fun x => (x, r))
  · intro x
    simp [realCut_iff, mem_planeFree, hr, lineFun]
  · rintro ⟨x, y⟩ ⟨_, h⟩
    exact ⟨x, Prod.ext rfl h.symm⟩
  · intro x y
    rw [plane_code_eq, code_eq_iff]
    simp

private theorem planeCount_insert_two (X Y Z : Finset ℝ) (r : ℝ) [DecidableEq ℝ]
    (hr : r ∉ Z) :
    planeCount X Y (insert r Z) =
      planeCount X Y Z + ((X ∪ Y.image (fun y => r - y)).card + 1) := by
  classical
  unfold planeCount
  rw [marks_insert_two, patterns_insert lineFun Prod.snd (marks X Y Z) (2, r)
    (by simpa [mem_marks] using hr) (1, 0) (by simp [lineFun])]
  congr 1
  apply plane_section _ _ (X ∪ Y.image (fun y => r - y)) (fun x => (x, r - x))
  · intro x
    have hx : x + (r - x) = r := by ring
    simp only [realCut_iff, mem_inter_iff, mem_planeFree, mem_ofPred_eq, lineFun,
      direction_two, hx, hr, not_false_eq_true, and_true, Finset.mem_union, not_or,
      Finset.mem_image]
    constructor
    · rintro ⟨hX, hY⟩
      exact ⟨hX, fun ⟨y, hy, he⟩ => hY ((show r - x = y by linarith) ▸ hy)⟩
    · rintro ⟨hX, hY⟩
      exact ⟨hX, fun h => hY ⟨r - x, h, by ring⟩⟩
  · rintro ⟨x, y⟩ ⟨_, h⟩
    change x + y = r at h
    exact ⟨x, Prod.ext rfl (by dsimp; linarith)⟩
  · intro x y
    rw [plane_code_eq, code_eq_iff]
    have hx := realCut_iff.mp x.prop
    have hy := realCut_iff.mp y.prop
    have compare (v : ℝ) (hv : v ∈ Y) :
        (r - x.1 < v ↔ r - y.1 < v) ↔ (x.1 < r - v ↔ y.1 < r - v) := by
      have hx' : x.1 ≠ r - v := fun h => hx (h ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hv))
      have hy' : y.1 ≠ r - v := fun h => hy (h ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hv))
      have hx'' : r - x.1 < v ↔ ¬ x.1 < r - v := by
        constructor
        · intro h₁ h₂
          linarith
        · intro h
          have := lt_of_le_of_ne (le_of_not_gt h) hx'.symm
          linarith
      have hy'' : r - y.1 < v ↔ ¬ y.1 < r - v := by
        constructor
        · intro h₁ h₂
          linarith
        · intro h
          have := lt_of_le_of_ne (le_of_not_gt h) hy'.symm
          linarith
      rw [hx'', hy'', not_iff_not]
    simp only [realId, ContinuousLinearMap.id_apply, id_eq, add_sub_cancel,
      iff_self, implies_true, and_true]
    constructor
    · rintro ⟨hX, hY⟩ a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact hX a h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (compare v hv).mp (hY v hv)
    · intro h
      exact ⟨fun a ha => h a (Finset.mem_union_left _ ha),
        fun v hv => (compare v hv).mpr (h _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hv)))⟩

private theorem planeCount_grid (X Y : Finset ℝ) :
    planeCount X Y ∅ = (X.card + 1) * (Y.card + 1) := by
  classical
  have hx : planeCount X ∅ ∅ = X.card + 1 := by
    induction X using Finset.induction_on with
    | empty =>
      have hm : marks ∅ ∅ ∅ = ∅ := by simp [marks]
      simp [planeCount, hm, patterns_empty]
    | insert r X hr ih =>
      rw [planeCount_insert_zero _ _ hr, ih, Finset.card_insert_of_notMem hr]
  induction Y using Finset.induction_on with
  | empty => simpa using hx
  | insert r Y hr ih =>
    rw [planeCount_insert_one _ _ _ hr, ih, Finset.card_insert_of_notMem hr]
    ring

private theorem planeCount_bound (X Y Z : Finset ℝ) :
    planeCount X Y Z ≤ (X.card + 1) * (Y.card + 1) + Z.card * (X.card + Y.card + 1) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp [planeCount_grid]
  | insert r Z hr ih =>
    rw [planeCount_insert_two _ _ _ _ hr, Finset.card_insert_of_notMem hr]
    have hc := Finset.card_union_le X (Y.image fun y => r - y)
    have hd := Finset.card_image_le (s := Y) (f := fun y => r - y)
    calc
      _ ≤ ((X.card + 1) * (Y.card + 1) + Z.card * (X.card + Y.card + 1)) +
          (X.card + Y.card + 1) := Nat.add_le_add ih (by omega)
      _ = _ := by ring

private theorem planeCount_exact (X Y Z : Finset ℝ)
    (h : ∀ r ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, x + y ≠ r) :
    planeCount X Y Z = (X.card + 1) * (Y.card + 1) + Z.card * (X.card + Y.card + 1) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp [planeCount_grid]
  | insert r Z hr ih =>
    have hd : Disjoint X (Y.image (fun y => r - y)) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
      exact h r (Finset.mem_insert_self _ _) _ hx y hy' (by ring)
    have hc : (Y.image (fun y => r - y)).card = Y.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      linarith
    rw [planeCount_insert_two _ _ _ _ hr, Finset.card_union_of_disjoint hd, hc,
      ih (fun s hs => h s (Finset.mem_insert_of_mem hs)), Finset.card_insert_of_notMem hr]
    ring

end Plane

section Triangle

open AffineMap

private abbrev TriangleBasis := AffineBasis (Fin 3) ℝ Plane

private def inside (b : TriangleBasis) : Set Plane :=
  interior (convexHull ℝ (range b))

private theorem inside_iff (b : TriangleBasis) (p : Plane) :
    p ∈ inside b ↔ ∀ i, 0 < b.coord i p := by
  rw [inside, b.interior_convexHull]
  rfl

private noncomputable def chart (b : TriangleBasis) (p : inside b) : Plane :=
  (Real.log (b.coord 1 p) - Real.log (b.coord 2 p),
    Real.log (b.coord 2 p) - Real.log (b.coord 0 p))

private noncomputable def mass (z : Plane) : ℝ := 1 + Real.exp (z.1 + z.2) + Real.exp z.2

private theorem mass_pos (z : Plane) : 0 < mass z := by
  unfold mass
  positivity

private noncomputable def weights (z : Plane) : Fin 3 → ℝ :=
  ![1 / mass z, Real.exp (z.1 + z.2) / mass z, Real.exp z.2 / mass z]

private theorem weights_sum (z : Plane) : (∑ i, weights z i) = 1 := by
  rw [Fin.sum_univ_three]
  change 1 / mass z + Real.exp (z.1 + z.2) / mass z + Real.exp z.2 / mass z = 1
  rw [← add_div, ← add_div]
  exact div_self (mass_pos z).ne'

private noncomputable def chartPoint (b : TriangleBasis) (z : Plane) : Plane :=
  Finset.univ.affineCombination ℝ b (weights z)

@[simp] private theorem coord_chartPoint (b : TriangleBasis) (z : Plane) (i : Fin 3) :
    b.coord i (chartPoint b z) = weights z i :=
  b.coord_apply_combination_of_mem (Finset.mem_univ _) (weights_sum z)

private theorem chartPoint_inside (b : TriangleBasis) (z : Plane) :
    chartPoint b z ∈ inside b := by
  rw [inside_iff]
  intro i
  rw [coord_chartPoint]
  fin_cases i
  · exact div_pos one_pos (mass_pos z)
  · exact div_pos (Real.exp_pos _) (mass_pos z)
  · exact div_pos (Real.exp_pos _) (mass_pos z)

private theorem chart_left (b : TriangleBasis) (p : inside b) :
    chartPoint b (chart b p) = p.1 := by
  have hp := (inside_iff b p).mp p.prop
  let a := b.coord 0 p
  let c := b.coord 2 p
  let d := b.coord 1 p
  have ha : 0 < a := hp 0
  have hc : 0 < c := hp 2
  have hd : 0 < d := hp 1
  have hsum : a + d + c = 1 := by
    simpa only [Fin.sum_univ_three] using b.sum_coord_apply_eq_one p.1
  have h₁ : Real.exp ((chart b p).1 + (chart b p).2) = d / a := by
    change Real.exp ((Real.log d - Real.log c) + (Real.log c - Real.log a)) = _
    rw [show (Real.log d - Real.log c) + (Real.log c - Real.log a) =
      Real.log d - Real.log a by ring, Real.exp_sub, Real.exp_log hd, Real.exp_log ha]
  have h₂ : Real.exp (chart b p).2 = c / a := by
    change Real.exp (Real.log c - Real.log a) = _
    rw [Real.exp_sub, Real.exp_log hc, Real.exp_log ha]
  have hm : mass (chart b p) = 1 / a := by
    rw [mass, h₁, h₂]
    field_simp
    linarith
  apply b.ext_elem
  intro i
  rw [coord_chartPoint]
  fin_cases i
  · change 1 / mass (chart b p) = a
    rw [hm]
    field_simp
  · change Real.exp ((chart b p).1 + (chart b p).2) / mass (chart b p) = d
    rw [h₁, hm]
    field_simp
  · change Real.exp (chart b p).2 / mass (chart b p) = c
    rw [h₂, hm]
    field_simp

private theorem chart_right (b : TriangleBasis) (z : Plane) :
    chart b ⟨chartPoint b z, chartPoint_inside b z⟩ = z := by
  have hm := (mass_pos z).ne'
  have h₁ := Real.log_div (Real.exp_ne_zero (z.1 + z.2)) hm
  have h₂ := Real.log_div (Real.exp_ne_zero z.2) hm
  have h₀ := Real.log_div one_ne_zero hm
  apply Prod.ext
  · change Real.log (b.coord 1 (chartPoint b z)) - Real.log (b.coord 2 (chartPoint b z)) = _
    rw [coord_chartPoint, coord_chartPoint]
    change Real.log (Real.exp (z.1 + z.2) / mass z) - Real.log (Real.exp z.2 / mass z) = _
    rw [h₁, h₂, Real.log_exp, Real.log_exp]
    ring
  · change Real.log (b.coord 2 (chartPoint b z)) - Real.log (b.coord 0 (chartPoint b z)) = _
    rw [coord_chartPoint, coord_chartPoint]
    change Real.log (Real.exp z.2 / mass z) - Real.log (1 / mass z) = _
    rw [h₂, h₀, Real.log_exp, Real.log_one]
    ring

private noncomputable def chartHomeomorph (b : TriangleBasis) : inside b ≃ₜ Plane where
  toFun := chart b
  invFun := fun z => ⟨chartPoint b z, chartPoint_inside b z⟩
  left_inv := fun p => Subtype.ext (chart_left b p)
  right_inv := chart_right b
  continuous_toFun := by
    have h (i : Fin 3) : Continuous (fun p : inside b => Real.log (b.coord i p)) :=
      ((continuous_barycentric_coord b i).comp continuous_subtype_val).log
        (fun p => ((inside_iff b p).mp p.prop i).ne')
    exact ((h 1).sub (h 2)).prodMk ((h 2).sub (h 0))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hmass : Continuous mass := by
      unfold mass
      fun_prop
    have hw (i : Fin 3) : Continuous (fun z => weights z i) := by
      fin_cases i
      · exact continuous_const.div hmass (fun z => (mass_pos z).ne')
      · exact ((continuous_fst.add continuous_snd).rexp).div hmass
          (fun z => (mass_pos z).ne')
      · exact continuous_snd.rexp.div hmass (fun z => (mass_pos z).ne')
    have h (z : Plane) : chartPoint b z = ∑ i : Fin 3, weights z i • b i := by
      rw [chartPoint, Finset.affineCombination_eq_linear_combination _ _ _ (weights_sum z)]
    rw [show chartPoint b = (fun z => ∑ i : Fin 3, weights z i • b i) from funext h]
    simp only [Fin.sum_univ_three]
    have H (i : Fin 3) : Continuous (fun z => weights z i • b i) :=
      (hw i).smul continuous_const
    exact ((H 0).add (H 1)).add (H 2)

private def sideJ (i : Fin 3) : Fin 3 := ![1, 2, 1] i

private def sideK (i : Fin 3) : Fin 3 := ![2, 0, 0] i

private theorem side_distinct (i : Fin 3) :
    sideJ i ≠ i ∧ sideK i ≠ i ∧ sideJ i ≠ sideK i := by
  fin_cases i <;> decide

private theorem side_cases (i l : Fin 3) : l = i ∨ l = sideJ i ∨ l = sideK i := by
  fin_cases i <;> fin_cases l <;> decide

private noncomputable def foot (b : TriangleBasis) (i : Fin 3) (r : ℝ) : Plane :=
  lineMap (b (sideK i)) (b (sideJ i)) (Real.exp r / (1 + Real.exp r))

private noncomputable def cevian (b : TriangleBasis) (ir : Fin 3 × ℝ) : Set Plane :=
  segment ℝ (b ir.1) (foot b ir.1 ir.2)

private theorem foot_open (b : TriangleBasis) (i : Fin 3) (r : ℝ) :
    foot b i r ∈ openSegment ℝ (b (sideK i)) (b (sideJ i)) := by
  rw [openSegment_eq_image_lineMap]
  have hp := Real.exp_pos r
  refine ⟨_, ⟨div_pos hp (by positivity), ?_⟩, rfl⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem exists_foot (b : TriangleBasis) (i : Fin 3) {p : Plane}
    (hp : p ∈ openSegment ℝ (b (sideK i)) (b (sideJ i))) : ∃ r, foot b i r = p := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  refine ⟨Real.log (t / (1 - t)), ?_⟩
  rw [foot, Real.exp_log (div_pos ht0 ht1)]
  congr 1
  have hd : 1 + t / (1 - t) = 1 / (1 - t) := by
    field_simp
    ring
  rw [hd, div_div_div_cancel_right₀ ht1.ne', div_one]

private theorem foot_coords (b : TriangleBasis) (i : Fin 3) (r : ℝ) :
    b.coord i (foot b i r) = 0 ∧
      b.coord (sideJ i) (foot b i r) = Real.exp r / (1 + Real.exp r) ∧
      b.coord (sideK i) (foot b i r) = 1 - Real.exp r / (1 + Real.exp r) := by
  obtain ⟨hji, hki, hjk⟩ := side_distinct i
  simp only [foot, AffineMap.apply_lineMap]
  simp [lineMap_apply_module, b.coord_apply_ne hji.symm,
    b.coord_apply_ne hki.symm, b.coord_apply_ne hjk, b.coord_apply_ne hjk.symm]

private theorem sum_side_coords (b : TriangleBasis) (i : Fin 3) (p : Plane) :
    b.coord i p + b.coord (sideJ i) p + b.coord (sideK i) p = 1 := by
  have h := b.sum_coord_apply_eq_one p
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp [sideJ, sideK] <;> linarith

private theorem mem_cevian_iff_ratio (b : TriangleBasis) (i : Fin 3) (r : ℝ) (p : inside b) :
    p.1 ∈ cevian b (i, r) ↔
      b.coord (sideJ i) p = Real.exp r * b.coord (sideK i) p := by
  have hp := (inside_iff b p).mp p.prop
  obtain ⟨hji, hki, _⟩ := side_distinct i
  obtain ⟨hfi, hfj, hfk⟩ := foot_coords b i r
  have he := Real.exp_pos r
  change p.1 ∈ segment ℝ (b i) (foot b i r) ↔ _
  rw [segment_eq_image_lineMap]
  have ratio : b.coord (sideJ i) (foot b i r) =
      Real.exp r * b.coord (sideK i) (foot b i r) := by
    rw [hfj, hfk]
    field_simp
    ring
  constructor
  · rintro ⟨t, _, ht⟩
    rw [← ht, apply_lineMap, apply_lineMap]
    simp only [lineMap_apply_module, smul_eq_mul, b.coord_apply_ne hji,
      b.coord_apply_ne hki, mul_zero, zero_add, ratio]
    ring
  · intro h
    let t := b.coord (sideJ i) p + b.coord (sideK i) p
    have hs := sum_side_coords b i p.1
    have hpos : 0 < t := add_pos (hp _) (hp _)
    have ht : t < 1 := by
      have := hp i
      dsimp [t]
      linarith
    refine ⟨t, ⟨hpos.le, ht.le⟩, b.ext_elem fun l => ?_⟩
    rcases side_cases i l with rfl | rfl | rfl
    · rw [apply_lineMap, lineMap_apply_module, b.coord_apply_eq, hfi]
      simp [t]
      linarith
    · rw [apply_lineMap, lineMap_apply_module, b.coord_apply_ne hji, hfj]
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      field_simp
      linarith
    · rw [apply_lineMap, lineMap_apply_module, b.coord_apply_ne hki, hfk]
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      field_simp
      linarith

private theorem direction_chart (b : TriangleBasis) (i : Fin 3) (p : inside b) :
    direction i (chart b p) = Real.log (b.coord (sideJ i) p) -
      Real.log (b.coord (sideK i) p) := by
  fin_cases i
  · rfl
  · rfl
  · change (Real.log (b.coord 1 p) - Real.log (b.coord 2 p)) +
        (Real.log (b.coord 2 p) - Real.log (b.coord 0 p)) = _
    change _ = Real.log (b.coord 1 p) - Real.log (b.coord 0 p)
    ring

private theorem mem_cevian_iff_line (b : TriangleBasis) (ir : Fin 3 × ℝ) (p : inside b) :
    p.1 ∈ cevian b ir ↔ lineFun ir (chart b p) = ir.2 := by
  obtain ⟨i, r⟩ := ir
  have hj := (inside_iff b p).mp p.prop (sideJ i)
  have hk := (inside_iff b p).mp p.prop (sideK i)
  rw [mem_cevian_iff_ratio]
  change _ ↔ direction i (chart b p) = r
  rw [direction_chart, ← Real.log_div hj.ne' hk.ne', ← Real.log_exp r,
    Real.log_injOn_pos.eq_iff (div_pos hj hk) (Real.exp_pos r), div_eq_iff hk.ne',
    Real.log_exp]

private def isCevian (b : TriangleBasis) (c : Set Plane) : Prop :=
  (∃ P ∈ openSegment ℝ (b 1) (b 2), c = segment ℝ (b 0) P) ∨
    (∃ P ∈ openSegment ℝ (b 2) (b 0), c = segment ℝ (b 1) P) ∨
    ∃ P ∈ openSegment ℝ (b 0) (b 1), c = segment ℝ (b 2) P

private theorem isCevian_iff (b : TriangleBasis) (c : Set Plane) :
    isCevian b c ↔ ∃ ir : Fin 3 × ℝ, c = cevian b ir := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [openSegment_symm] at hp
      obtain ⟨r, hr⟩ := exists_foot b 0 hp
      exact ⟨(0, r), congrArg (segment ℝ (b 0)) hr.symm⟩
    · rw [openSegment_symm] at hp
      obtain ⟨r, hr⟩ := exists_foot b 1 hp
      exact ⟨(1, r), congrArg (segment ℝ (b 1)) hr.symm⟩
    · obtain ⟨r, hr⟩ := exists_foot b 2 hp
      exact ⟨(2, r), congrArg (segment ℝ (b 2)) hr.symm⟩
  · rintro ⟨⟨i, r⟩, rfl⟩
    have h := foot_open b i r
    fin_cases i
    · exact Or.inl ⟨_, openSegment_symm ℝ (b 2) (b 1) ▸ h, rfl⟩
    · exact Or.inr (Or.inl ⟨_, openSegment_symm ℝ (b 0) (b 2) ▸ h, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, h, rfl⟩)

private noncomputable def levels (s : Finset (Fin 3 × ℝ)) (i : Fin 3) : Finset ℝ := by
  classical
  exact (s.filter fun ir => ir.1 = i).image Prod.snd

private theorem mem_levels {s : Finset (Fin 3 × ℝ)} {i : Fin 3} {r : ℝ} :
    r ∈ levels s i ↔ (i, r) ∈ s := by
  classical
  simp only [levels, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨j, t, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨i, r, ⟨h, rfl⟩, rfl⟩

private theorem marks_levels (s : Finset (Fin 3 × ℝ)) :
    marks (levels s 0) (levels s 1) (levels s 2) = s := by
  ext ⟨i, r⟩
  fin_cases i <;> simp [mem_marks, mem_levels]

private theorem card_marks (X Y Z : Finset ℝ) :
    (marks X Y Z).card = X.card + Y.card + Z.card := by
  classical
  have dis (i j : Fin 3) (hij : i ≠ j) (U V : Finset ℝ) :
      Disjoint (U.image fun r => (i, r)) (V.image fun r => (j, r)) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨k, r⟩ hu hv
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp hu
    obtain ⟨v, _, hf⟩ := Finset.mem_image.mp hv
    exact hij ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)
  have inj (i : Fin 3) : Function.Injective (fun r : ℝ => (i, r)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [marks, Finset.card_union_of_disjoint ((dis 0 2 (by decide) X Z).sup_left
    (dis 1 2 (by decide) Y Z)), Finset.card_union_of_disjoint (dis 0 1 (by decide) X Y)]
  rw [Finset.card_image_of_injective _ (inj 0), Finset.card_image_of_injective _ (inj 1),
    Finset.card_image_of_injective _ (inj 2)]

private theorem cevian_components (b : TriangleBasis) {n : ℕ} (a : Fin n → Fin 3 × ℝ)
    (s : Finset (Fin 3 × ℝ)) (hs : ∀ ir, ir ∈ s ↔ ∃ i, a i = ir) :
    Nat.card (ConnectedComponents ↥(inside b \ ⋃ i, cevian b (a i))) =
      (patterns lineFun Prod.snd s (planeFree s)).card := by
  let V : Set Plane := ⋃ i, cevian b (a i)
  let e : ↥(inside b \ V) ≃ₜ {p : inside b // p.1 ∉ V} :=
    { toFun := fun p => ⟨⟨p.1, p.prop.1⟩, p.prop.2⟩
      invFun := fun p => ⟨p.1.1, p.1.prop, p.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have he (p : inside b) : p.1 ∉ V ↔ chartHomeomorph b p ∈ planeFree s := by
    change p.1 ∉ V ↔ ∀ ir ∈ s, lineFun ir (chart b p) ≠ ir.2
    simp only [V, mem_iUnion, not_exists, mem_cevian_iff_line]
    constructor
    · intro h ir hir
      obtain ⟨i, rfl⟩ := (hs ir).mp hir
      exact h i
    · intro h i
      exact h (a i) ((hs _).mpr ⟨i, rfl⟩)
  let g : ↥(inside b \ V) ≃ₜ planeFree s := e.trans ((chartHomeomorph b).subtype he)
  have hf (z : planeFree s) : IsConnected (g ⁻¹' {z}) := by
    have hx : g ⁻¹' {z} = {g.symm z} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => g.injective (h.trans (g.apply_symm_apply z).symm),
        fun h => (congrArg g h).trans (g.apply_symm_apply z)⟩
    rw [hx]
    exact isConnected_singleton
  have hcard := Nat.card_congr (g.isQuotientMap.connectedComponentsHomeomorph hf).toEquiv
  exact hcard.trans (components_card lineFun Prod.snd s)

end Triangle

section Maximum

private def score (a b c : ℕ) : ℕ := (a + 1) * (b + 1) + c * (a + b + 1)

private theorem score_bound {a b c n : ℕ} (h : a + b + c ≤ n) :
    score a b c ≤ ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  have hs : score a b c = a + b + c + 1 + (a * b + b * c + c * a) := by
    unfold score
    ring
  have hp : score a b c ≠ 0 := by omega
  by_contra! hn
  have hc : ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ ≤ score a b c - 1 := by omega
  have hc' := Nat.ceil_le.mp hc
  rw [Nat.cast_sub (by omega : 1 ≤ score a b c), hs] at hc'
  push_cast at hc'
  have hsum : (a : ℚ) + b + c ≤ n := by exact_mod_cast h
  have hsq : ((a : ℚ) + b + c)^2 ≤ (n : ℚ)^2 := by
    gcongr
  have hpair : 3 * ((a : ℚ) * b + (b : ℚ) * c + (c : ℚ) * a) ≤ (n : ℚ)^2 := by
    nlinarith [sq_nonneg ((a : ℚ) - b), sq_nonneg ((b : ℚ) - c), sq_nonneg ((c : ℚ) - a)]
  nlinarith

private theorem balanced_score (n : ℕ) :
    ∃ a b c : ℕ, a + b + c = n ∧ score a b c = ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  refine ⟨n / 3, (n + 1) / 3, (n + 2) / 3, by omega, ?_⟩
  let k := n / 3
  have hcases : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by omega
  change score k ((n + 1) / 3) ((n + 2) / 3) = _
  have hp : 0 < score k ((n + 1) / 3) ((n + 2) / 3) := by
    unfold score
    positivity
  symm
  apply (Nat.ceil_eq_iff hp.ne').mpr
  rw [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_one]
  rcases hcases with h | h | h
  · have h₁ : (n + 1) / 3 = k := by omega
    have h₂ : (n + 2) / 3 = k := by omega
    rw [h₁, h₂]
    rw [h]
    unfold score
    push_cast
    constructor <;> nlinarith
  · have h₁ : (n + 1) / 3 = k := by omega
    have h₂ : (n + 2) / 3 = k + 1 := by omega
    rw [h₁, h₂]
    rw [h]
    unfold score
    push_cast
    constructor <;> nlinarith
  · have h₁ : (n + 1) / 3 = k + 1 := by omega
    have h₂ : (n + 2) / 3 = k + 1 := by omega
    rw [h₁, h₂]
    rw [h]
    unfold score
    push_cast
    constructor <;> nlinarith

private theorem exists_plane_max (n : ℕ) :
    ∃ X Y Z : Finset ℝ, (marks X Y Z).card = n ∧
      planeCount X Y Z = ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  classical
  obtain ⟨a, b, c, hn, he⟩ := balanced_score n
  let X := (Finset.range a).image (fun i : ℕ => (i : ℝ))
  let Y := (Finset.range b).image (fun i : ℕ => (i : ℝ))
  let Z := (Finset.range c).image (fun i : ℕ => (i : ℝ) + 1 / 2)
  have hinj : Function.Injective (fun i : ℕ => (i : ℝ)) := Nat.cast_injective
  have hX : X.card = a := by simp [X, Finset.card_image_of_injective _ hinj]
  have hY : Y.card = b := by simp [Y, Finset.card_image_of_injective _ hinj]
  have hZ : Z.card = c := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective, Finset.card_range]
    exact fun _ _ h => hinj (add_right_cancel h)
  refine ⟨X, Y, Z, by rwa [card_marks, hX, hY, hZ], ?_⟩
  have h : ∀ r ∈ Z, ∀ x ∈ X, ∀ y ∈ Y, x + y ≠ r := by
    intro r hr x hx y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    intro h
    have hv : (2 : ℝ) * (i + j) = 2 * k + 1 := by linarith
    have hn' : (2 : ℕ) * (i + j) = 2 * k + 1 := by exact_mod_cast hv
    omega
  rw [planeCount_exact X Y Z h, hX, hY, hZ]
  exact he

private theorem max_for_basis (b : TriangleBasis) (n : ℕ) :
    IsGreatest {r : ℕ | ∃ c : Fin n → Set Plane, (∀ i, isCevian b (c i)) ∧
      Nat.card (ConnectedComponents ↥(inside b \ ⋃ i, c i)) = r}
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  classical
  constructor
  · obtain ⟨X, Y, Z, hs, hm⟩ := exists_plane_max n
    let s := marks X Y Z
    let e : Fin n ≃ ↥s := Fintype.equivOfCardEq (by simpa using hs.symm)
    let a (i : Fin n) : Fin 3 × ℝ := e i
    refine ⟨fun i => cevian b (a i), fun i => (isCevian_iff b _).mpr ⟨a i, rfl⟩, ?_⟩
    rw [cevian_components b a s (fun ir => ?_)]
    · exact hm
    · exact ⟨fun h => ⟨e.symm ⟨ir, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨ir, h⟩)⟩,
        fun ⟨i, hi⟩ => hi ▸ (e i).prop⟩
  · rintro r ⟨c, hc, rfl⟩
    choose a ha using fun i => (isCevian_iff b (c i)).mp (hc i)
    let s := Finset.univ.image a
    have hs (ir : Fin 3 × ℝ) : ir ∈ s ↔ ∃ i, a i = ir := by simp [s]
    have hu : c = fun i => cevian b (a i) := funext ha
    rw [hu, cevian_components b a s hs]
    let X := levels s 0
    let Y := levels s 1
    let Z := levels s 2
    have he : marks X Y Z = s := marks_levels s
    have hn : X.card + Y.card + Z.card ≤ n := by
      rw [← card_marks, he]
      exact Finset.card_image_le.trans_eq (by simp)
    rw [← he]
    exact (planeCount_bound X Y Z).trans (score_bound hn)

end Maximum

@[expose] public section

/-- **Zakharov's conjecture on regions cut by cevians.** Let $A$, $B$, $C$ be affinely independent
points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment joining a vertex
of $T$ to a point of the open side opposite it. The regions cut out by cevians
$c_1, \dots, c_n$ are the connected components of the interior of $T$ minus
$c_1 \cup \dots \cup c_n$. Then for every $n \ge 0$, the maximum number of regions cut out by
$n$ cevians (not necessarily distinct) is $\lceil (n+1)(n+2)/3 \rceil$ (A007980).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 14 (`jis-2026-26.1.8-thm-14`). -/
public theorem cevian_max_regions (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    IsGreatest {r : ℕ | ∃ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r}
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  let b : TriangleBasis :=
    ⟨![A, B, C], hT, hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  have hr : range b = {A, B, C} := by
    change range (![A, B, C] : Fin 3 → Plane) = _
    ext x
    simp [or_comm, or_left_comm]
  have hi : inside b = interior (convexHull ℝ {A, B, C}) := by rw [inside, hr]
  have hA : b 0 = A := rfl
  have hB : b 1 = B := rfl
  have hC : b 2 = C := rfl
  let feasible (U : Set Plane) : Set ℕ :=
    {r | ∃ c : Fin n → Set Plane, (∀ i, isCevian b (c i)) ∧
      Nat.card (ConnectedComponents ↥(U \ ⋃ i, c i)) = r}
  have he (c : Set Plane) : isCevian b c ↔
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨
        (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P := by
    simp only [isCevian, hA, hB, hC]
  have hm : IsGreatest (feasible (interior (convexHull ℝ {A, B, C})))
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
    rw [← hi]
    exact max_for_basis b n
  simpa only [feasible, he] using hm

end

end MetaMathlibExt
