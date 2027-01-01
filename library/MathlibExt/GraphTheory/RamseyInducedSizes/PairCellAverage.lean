/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PairFiber
public import MathlibExt.GraphTheory.RamseyInducedSizes.SplitPairVariance
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Averaging the atom bound over split-pair cells

Within a cell with `j` split pairs, all `2 ^ j` orientations occur, and at most the middle binomial
coefficient many yield any specified sum. The averaging inequality retains the exact cell sizes.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem ordered_endpoints {V : Type*} [DecidableEq V] (J : Finset (Finset V)) (w : V → ℤ)
    (hd : (J : Set (Finset V)).Pairwise Disjoint)
    (hw : ∀ D ∈ J, ∃ a b, D = {a, b} ∧ w a ≠ w b) :
    ∃ e : (↥J × Bool) ↪ V, (∀ i : J, i.val = {e (i, false), e (i, true)}) ∧
      ∀ i : J, w (e (i, false)) < w (e (i, true)) := by
  classical
  have h (i : J) : ∃ a b, i.val = {a, b} ∧ w a < w b := by
    obtain ⟨a, b, he, hn⟩ := hw _ i.property
    obtain hlt | hgt := lt_or_gt_of_ne hn
    · exact ⟨a, b, he, hlt⟩
    · exact ⟨b, a, he.trans (pair_comm a b), hgt⟩
  choose a b hab hlt using h
  let f (z : ↥J × Bool) := if z.2 then b z.1 else a z.1
  have hf (i : J) (k : Bool) : f (i, k) ∈ i.val := by rw [hab]; cases k <;> simp [f]
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ heq
    have hij : i = j := by
      by_contra hn
      have hdij := hd i.property j.property (fun hv => hn (Subtype.ext hv))
      exact disjoint_left.mp hdij (hf i k) (heq ▸ hf j l)
    subst j
    have hne : a i ≠ b i := fun h => (hlt i).ne (congrArg w h)
    cases k <;> cases l
    · rfl
    · exact (hne heq).elim
    · exact (hne heq.symm).elim
    · rfl
  exact ⟨⟨f, hinj⟩, hab, hlt⟩

private theorem cell_bounds {V : Type*} [DecidableEq V] (U : Finset V) (F J : Finset (Finset V))
    (R : Finset V) (m : ℕ) (w : V → ℤ) (t : ℤ)
    (hU : ∀ D ∈ F, D ⊆ U) (hd : (F : Set (Finset V)).Pairwise Disjoint)
    (hw : ∀ D ∈ F, ∃ a b, D = {a, b} ∧ w a ≠ w b)
    (hk : (J, R) ∈ (U.powersetCard m).image (pairCell F)) :
    let B := (U.powersetCard m).filter (fun x => pairCell F x = (J, R))
    B.card = 2 ^ J.card ∧
      (B.filter fun x => ∑ v ∈ x, w v = t).card ≤ J.card.choose (J.card / 2) := by
  obtain ⟨x, hx, hxk⟩ := mem_image.mp hk
  have hj : (F.filter fun D => (x ∩ D).card = 1) = J := congrArg Prod.fst hxk
  have hjF : J ⊆ F := hj ▸ filter_subset _ _
  obtain ⟨e, he, hlt⟩ := ordered_endpoints J w (fun _ h _ h' => hd (hjF h) (hjF h'))
    (fun D hD => hw D (hjF hD))
  have hr : x \ J.biUnion id = R := by simpa only [pairCell, hj] using congrArg Prod.snd hxk
  have hR (i : J) (k : Bool) : e (i, k) ∉ R := by
    rw [← hr]
    intro hv
    apply (mem_sdiff.mp hv).2
    refine mem_biUnion.mpr ⟨i.val, i.property, ?_⟩
    change e (i, k) ∈ i.val
    rw [he]
    cases k <;> simp
  dsimp only
  rw [pairCell_fiber U F J x R hx hU hd hxk e he]
  simpa only [Fintype.card_coe] using And.intro (card_pairChoices e R hR)
    (card_pairChoices_weight e R hR w hlt t)

/-- The proportion of the Boolean cube of dimension `j` occupied by its middle layer. -/
@[expose] public noncomputable def middleLayerFraction (j : ℕ) : ℝ :=
  (j.choose (j / 2) : ℝ) / 2 ^ j

/-- Given disjoint pairs in `U`, each with two unequal integer weights, the number of samples of
size `m` and weight `t` is at most the sum over all samples of the middle-layer fraction for the
number of split pairs in that sample. -/
public theorem count_weight_le_sum_middle {V : Type*} [DecidableEq V] (U : Finset V)
    (F : Finset (Finset V)) (w : V → ℤ) (m : ℕ) (t : ℤ) (hU : ∀ D ∈ F, D ⊆ U)
    (hd : (F : Set (Finset V)).Pairwise Disjoint) (hw : ∀ D ∈ F, ∃ a b, D = {a, b} ∧ w a ≠ w b) :
    (((U.powersetCard m).filter fun x => ∑ v ∈ x, w v = t).card : ℝ) ≤
      ∑ x ∈ U.powersetCard m, middleLayerFraction (splitCount F x) := by
  classical
  let S := U.powersetCard m
  let K := S.image (pairCell F)
  let hit (x : Finset V) : ℝ := if ∑ v ∈ x, w v = t then 1 else 0
  have hmap : ∀ x ∈ S, pairCell F x ∈ K := fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
  rw [← sum_boole]
  change ∑ x ∈ S, hit x ≤ ∑ x ∈ S, middleLayerFraction (splitCount F x)
  rw [← sum_fiberwise_of_maps_to hmap hit,
    ← sum_fiberwise_of_maps_to hmap (fun x => middleLayerFraction (splitCount F x))]
  apply sum_le_sum
  rintro ⟨J, R⟩ hk
  let B := S.filter fun x => pairCell F x = (J, R)
  obtain ⟨hc, ht⟩ := cell_bounds U F J R m w t hU hd hw hk
  change B.card = 2 ^ J.card at hc
  have hcnt (x : Finset V) (hx : x ∈ B) : splitCount F x = J.card :=
    congrArg (fun g : Finset (Finset V) × Finset V => g.1.card) (mem_filter.mp hx).2
  change ∑ x ∈ B, hit x ≤ ∑ x ∈ B, middleLayerFraction (splitCount F x)
  rw [sum_congr rfl (fun x hx => congrArg middleLayerFraction (hcnt x hx)), sum_const,
    nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat, middleLayerFraction,
    mul_comm ((2 : ℝ) ^ J.card), div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
  exact (sum_boole (fun x => ∑ v ∈ x, w v = t) B).le.trans (Nat.cast_le.mpr ht)

end MathlibExt.GraphTheory.RamseyInducedSizes
