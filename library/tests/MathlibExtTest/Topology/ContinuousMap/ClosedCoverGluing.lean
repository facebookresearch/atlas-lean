/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.ClosedCoverGluing
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! # Infinite closed pasting and failure of compact-open descent for an ordinary quotient -/

noncomputable section

open Set Filter Topology ContinuousMap ContinuousMap.CompactOpenDescent
open scoped Topology

namespace CompactOpenDescentTest

private def tile (i : ℤ) : Set ℝ := Icc (i : ℝ) (i + 1)

private lemma tiles : LocallyFinite tile :=
  locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.mpr tendsto_id))

private lemma cover : ⋃ i, tile i = univ := iUnion_eq_univ_iff.mpr fun x =>
  ⟨⌊x⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

private def hump (i : ℤ) : C(tile i, ℝ) :=
  ⟨fun x => (x.val - i) * (i + 1 - x.val), by fun_prop⟩

private lemma agree : Matching tile hump := by
  intro i j x hi hj
  change (i : ℝ) ≤ x ∧ x ≤ i + 1 at hi
  change (j : ℝ) ≤ x ∧ x ≤ j + 1 at hj
  change (x - i) * (i + 1 - x) = (x - j) * (j + 1 - x)
  rcases lt_trichotomy i j with h | rfl | h
  · have le : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [show x = j by linarith, show (i : ℝ) + 1 = j by linarith]; ring
  · rfl
  · have le : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    rw [show x = i by linarith, show (j : ℝ) + 1 = i by linarith]; ring

-- A periodic piecewise polynomial is glued through genuine one-point overlaps.
example : ∃ f : C(ℝ, ℝ), (∀ i (x : tile i), f x = hump i x) ∧ f (1 / 2) = 1 / 4 ∧ f 5 = 0 := by
  let g : {g // Matching (Y := ℝ) tile g} := ⟨hump, agree⟩
  let e := matchingHomeomorph (Y := ℝ) tile (fun _ => isClosed_Icc) tiles cover
  have val (i) (x : tile i) : e.symm g x = hump i x :=
    matchingHomeomorph_symm_apply _ _ _ _ g i x
  refine ⟨e.symm g, val, ?_, ?_⟩
  · exact (val 0 ⟨1/2, by norm_num [tile]⟩).trans (by norm_num [hump])
  · exact (val 4 ⟨5, by norm_num [tile]⟩).trans (by norm_num [hump])

-- Merely giving continuous maps on the pieces is not enough at their common endpoint.
example : ¬ ∃ f : C(ℝ, ℝ), ∀ i, f.restrict (tile i) = const (tile i) (i : ℝ) := by
  rintro ⟨f, h⟩
  have a := DFunLike.congr_fun (h 0) (⟨1, by norm_num [tile]⟩ : tile 0)
  have b := DFunLike.congr_fun (h 1) (⟨1, by norm_num [tile]⟩ : tile 1)
  change f 1 = (0 : ℤ) at a; change f 1 = (1 : ℤ) at b; norm_num at a b; linarith

-- Fold the real line onto the nonnegative reals by absolute value. Descent of
-- the square function computes at either preimage; the signed coordinate cannot descend.
private abbrev Pos := Set.Ici (0 : ℝ)
private def fold : C(ℝ, Pos) := ⟨fun x => ⟨|x|, abs_nonneg x⟩, continuous_abs.subtype_mk _⟩
private lemma fold_section (x : Pos) : fold x = x := Subtype.ext (abs_of_nonneg x.property)

private lemma fold_quotient : IsQuotientMap fold := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨fun x => ⟨x, fold_section x⟩, fun F => ⟨fun h => h.preimage fold.continuous, fun h => ?_⟩⟩
  have eq : (Subtype.val : Pos → ℝ) ⁻¹' (fold ⁻¹' F) = F := Set.ext fun x => by
    change fold x ∈ F ↔ x ∈ F; rw [fold_section]
  exact eq ▸ h.preimage continuous_subtype_val

private lemma fold_lifts (K : Set Pos) (hK : IsCompact K) :
    ∃ L : Set ℝ, IsCompact L ∧ fold '' L = K := by
  refine ⟨Subtype.val '' K, hK.image continuous_subtype_val, ?_⟩
  rw [image_image]; simp [fold_section]

example : ∃ f : C(Pos, ℝ), (∀ x, f (fold x) = x ^ 2) ∧ f (fold (-3)) = 9 := by
  let sq : C(ℝ, ℝ) := ⟨fun x => x ^ 2, by fun_prop⟩
  have h : Function.FactorsThrough sq fold := by
    intro x y e; have he : |x| = |y| := congrArg Subtype.val e
    change x ^ 2 = y ^ 2; rw [← sq_abs x, ← sq_abs y, he]
  let g : {g : C(ℝ, ℝ) // Function.FactorsThrough g fold} := ⟨sq, h⟩
  let f := (quotientHomeomorph fold fold_quotient fold_lifts).symm g
  have eq (x : ℝ) : f (fold x) = x ^ 2 := quotientHomeomorph_symm_apply _ _ _ g x
  exact ⟨f, eq, (eq _).trans (by norm_num)⟩

example : ¬ ∃ f : C(Pos, ℝ), f.comp fold = ContinuousMap.id ℝ := by
  rintro ⟨f, h⟩; have e : fold (-1) = fold 1 := by apply Subtype.ext; norm_num [fold]
  have bad := (DFunLike.congr_fun h (-1)).symm.trans ((congrArg f e).trans (DFunLike.congr_fun h 1))
  exact (by norm_num : (-1 : ℝ) ≠ 1) bad

-- Disjointly present the real line by all its compact countable subspaces. This is a
-- quotient map: the range of a convergent sequence together with its limit occurs
-- as one piece. Yet no compact set upstairs can cover the whole unit interval.
private abbrev Piece := {A : Set ℝ // A.Countable ∧ IsCompact A}
private abbrev Total := Σ A : Piece, A.val
private def readPoint : C(Total, ℝ) := sigma fun _ => ⟨Subtype.val, continuous_subtype_val⟩

private lemma quotient_readPoint : IsQuotientMap readPoint := by
  apply isQuotientMap_iff_isClosed.mpr; constructor
  · intro x; exact ⟨⟨⟨{x}, countable_singleton x, isCompact_singleton⟩, x, rfl⟩, rfl⟩
  · intro F; refine ⟨fun h => h.preimage readPoint.continuous, fun h => ?_⟩
    apply IsSeqClosed.isClosed; intro u x hu hx
    let A : Piece := ⟨insert x (range u), (countable_range _).insert _, hx.isCompact_insert_range⟩
    let v (n : ℕ) : A.val := ⟨u n, Or.inr ⟨n, rfl⟩⟩
    let z : A.val := ⟨x, Or.inl rfl⟩
    have conv : Tendsto v atTop (𝓝 z) := tendsto_subtype_rng.mpr hx
    exact (h.preimage (continuous_sigmaMk (i := A))).mem_of_tendsto conv (Eventually.of_forall hu)

private lemma countable_image {K : Set Total} (hK : IsCompact K) : (readPoint '' K).Countable := by
  obtain ⟨s, t, fin, _, rfl⟩ := hK.sigma_exists_finite_sigma_eq K
  refine (fin.countable.biUnion (fun i _ => i.property.1)).mono ?_
  rintro _ ⟨⟨i, z⟩, hz, rfl⟩; exact mem_biUnion hz.1 z.property

example : IsQuotientMap readPoint ∧
    ¬ IsInducing (fun f : C(ℝ, Prop) => f.comp readPoint) := by
  refine ⟨quotient_readPoint, fun hi => ?_⟩
  obtain ⟨L, hL, eq⟩ := (compact_lifts_iff_sierpinski _).mpr hi (Icc 0 1) isCompact_Icc
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Icc_countable_iff.mp (eq ▸ countable_image hL))

-- Even a quotient presentation by closed compact pieces does not guarantee the
-- compact-open topology is induced by the individual restrictions.
example : (∀ A : Piece, IsClosed A.val) ∧ (⋃ A : Piece, A.val) = univ ∧
    ¬ IsInducing (fun (f : C(ℝ, Prop)) (A : Piece) => f.restrict A.val) := by
  refine ⟨fun A => A.property.2.isClosed, iUnion_eq_univ_iff.mpr fun x =>
    ⟨⟨{x}, countable_singleton x, isCompact_singleton⟩, rfl⟩, fun hi => ?_⟩
  obtain ⟨J, k, fin, _, eq⟩ := (compact_decompositions_iff (fun A : Piece => A.val)).mpr hi
    (Icc 0 1) isCompact_Icc
  have ct := fin.countable.biUnion (fun (i : Piece) _ => i.property.1)
  have small : (Icc (0 : ℝ) 1).Countable := ct.mono (eq ▸ iUnion₂_mono fun i _ =>
    image_subset_iff.mpr fun x _ => x.property)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Icc_countable_iff.mp small)

-- Two copies of the one-point space have the diagonal as matching locus. With a
-- Sierpiński target this locus is not closed, even though the cover is finite and closed.
example : let S := fun _ : Bool => (univ : Set Unit)
    ¬ IsClosed {g : ∀ i, C(S i, Prop) | Matching S g} := by
  intro S h
  let F (p : Prop) (i : Bool) := const (S i) (if i then p else True)
  have cont : Continuous F := continuous_pi fun i => by
    cases i
    · exact (continuous_const : Continuous (fun _ : Prop => const (S false) True))
    · exact (continuous_const' : Continuous (const (S true) : Prop → C(S true, Prop)))
  have limit : Tendsto (fun _ : ℕ => True) atTop (𝓝 False) := by simp
  have all : ∀ p, Matching S (F p) ↔ p := by
    intro p; constructor
    · intro hm; have e := hm true false () trivial trivial
      exact of_eq_true (show p = True from e)
    · intro hp i j x a b; simp [F, hp]
  exact (all False).mp ((h.preimage cont).mem_of_tendsto limit
    (Eventually.of_forall fun _ => (all True).mpr trivial))

end CompactOpenDescentTest
