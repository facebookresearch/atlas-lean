/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.ForestBranchConditioning
import Mathlib.Tactic

/-!
# A three-state branch with biased residual edges

The three rooted trees have weights $15$, $21$ and $14$. Conditioning on the direct branch
from zero to the root two leaves vertex one free. Its edge into the *new* root zero must
still be allowed, with its original weight five rather than seven.
-/

noncomputable section

namespace MathlibExtTest.ForestBranchConditioning

open ProbabilityTheory ProbabilityTheory.ForestBranch MeasureTheory Finset Function
open scoped NNReal ENNReal

private abbrev V := Fin 3
private def R : Finset V := {2}
private def B : Finset V := {0}
private def w : V → V → ℝ≥0 := ![![0, 2, 3], ![5, 0, 7], ![0, 0, 0]]
private def g : V → V := fun _ ↦ 2
private def direct : Set (V → V) := {f | ∀ x ∈ B, f x = g x}
private def trees : Finset (V → V) := {![2, 0, 2], ![2, 2, 2], ![1, 2, 2]}

private lemma z : partition w R = 50 := by
  have catalog : univ.filter (fun f : V → V ↦ (∀ x ∈ R, f x = x) ∧
      ∀ x, f^[Rᶜ.card] x ∈ R) = trees := by decide
  have total : partition w R = ∑ f ∈ trees, ∏ x ∈ Rᶜ, w x (f x) :=
    congrArg (fun t : Finset (V → V) ↦ ∑ f ∈ t, ∏ x ∈ Rᶜ, w x (f x)) catalog
  rw [total, show Rᶜ = ({0, 1} : Finset V) by decide]
  have e₁ : (![2, 0, 2] : V → V) ∉ ({![2, 2, 2], ![1, 2, 2]} : Finset (V → V)) := by decide
  have e₂ : (![2, 2, 2] : V → V) ≠ ![1, 2, 2] := by decide
  norm_num [trees, w, sum_insert e₁, e₂]

private lemma zr : partition w (R ∪ B) = 12 := by
  rw [show R ∪ B = ({1} : Finset V)ᶜ by decide, partition_one_free,
    show (univ : Finset V).erase 1 = {0, 2} by decide]; norm_num [w]

private lemma adm : Admissible R B g := by
  constructor
  · decide
  · intro x hx; have : x = 0 := mem_singleton.mp hx; subst x; exact ⟨1, by decide⟩

private lemma mass : law w R direct = 18 / 25 := by
  rw [direct, agreement_probability w adm, z, zr]; norm_num [B, w, g]

example : law w R direct = 18 / 25 ∧
    (((law w R)[|direct]).map (cut B)) {![0, 0, 2]} = 5 / 12 := by
  refine ⟨mass, ?_⟩
  have ne : law w R direct ≠ 0 := by rw [mass]; norm_num
  rw [direct, map_cut_cond w adm ne]
  have forest : Rooted (R ∪ B) (![0, 0, 2] : V → V) := (rooted_iff_iterate ..).2 (by decide)
  rw [(law_singleton w (R ∪ B) _).1 forest, zr, show (R ∪ B)ᶜ = ({1} : Finset V) by decide]
  norm_num [w]

-- The indirect branch exposes both nonroots, not just the first one.
example : law w R {f | f 0 = 1 ∧ f 1 = 2} = 7 / 25 := by
  let zpath : Fin (2 + 1) ↪ V := Function.Embedding.refl V
  have H := (branch_probability_and_cut w R zpath (by decide)
    (by decide : ∀ i : Fin 2, zpath i.castSucc ∉ R)).1
  have eq : {f : V → V | ∀ i : Fin 2, f (zpath i.castSucc) = zpath i.succ} =
      {f | f 0 = 1 ∧ f 1 = 2} := by ext f; simp [Fin.forall_fin_two, zpath]
  have all : R ∪ univ.image (fun i : Fin 2 ↦ zpath i.castSucc) = univ := by decide
  rw [← eq, H, all, partition_univ, z]; norm_num [Fin.prod_univ_two, zpath, w]

-- A nonroot-to-nonroot edge by itself is not an admissible revealed branch.
example : ¬ Admissible R B (fun _ ↦ (1 : V)) := by
  rintro ⟨_, h⟩; obtain ⟨k, hk⟩ := h 0 (by decide)
  cases k with
  | zero => exact (by decide : (0 : V) ∉ R) hk
  | succ k =>
    let F (x : V) := if x ∈ B then (1:V) else x
    change F^[k + 1] 0 ∈ R at hk
    rw [iterate_succ_apply, show F 0 = 1 by decide,
      iterate_fixed (show F 1 = 1 by decide)] at hk
    exact (by decide : (1 : V) ∉ R) hk


-- Reversing which of two revealed vertices comes first is a genuine mixture.
-- Vertex 3 remains free and may still attach to either revealed vertex.
private abbrev U := Fin 4
private def roots : Finset U := {2}
private def revealed : Finset U := {0, 1}
private def order (i : Bool) : U → U := if i then ![1, 2, 2, 3] else ![2, 0, 2, 3]
private def orders : Set (U → U) := ⋃ i ∈ (univ : Finset Bool),
  {f | ∀ x ∈ revealed, f x = order i x}

example : let law₀ := law (fun _ _ : U ↦ (1 : ℝ≥0)) roots
    (law₀[|orders]).map (cut revealed) {![0, 1, 2, 0]} = 1 / 3 := by
  let W := fun _ _ : U ↦ (1 : ℝ≥0)
  have valid (i : Bool) : Admissible roots revealed (order i) := by
    refine ⟨by decide, fun x hx ↦ ⟨2, ?_⟩⟩
    exact (by decide : ∀ i : Bool, ∀ x ∈ revealed,
      (fun y ↦ if y ∈ revealed then order i y else y)^[2] x ∈ roots) i x hx
  have rem : roots ∪ revealed = ({3} : Finset U)ᶜ := by decide
  have Z : partition W (roots ∪ revealed) = 3 := by
    rw [rem, partition_one_free]; norm_num [W, card_erase_of_mem]
  have hp : 0 < law W roots {f | ∀ x ∈ revealed, f x = order false x} :=
    (agreement_pos_iff W (valid false)).mpr ⟨fun _ _ ↦ one_pos, by rw [Z]; norm_num⟩
  have sub : {f | ∀ x ∈ revealed, f x = order false x} ⊆ orders := fun _ hf ↦
    Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion.mpr ⟨mem_univ _, hf⟩⟩
  have pos : law W roots orders ≠ 0 := (hp.trans_le (measure_mono sub)).ne'
  change ((law W roots)[|orders]).map (cut revealed) _ = _
  have D : ((law W roots)[|orders]).map (cut revealed) = law W (roots ∪ revealed) :=
    map_cut_cond_family W roots revealed univ order (fun i _ ↦ valid i) pos
  rw [D, (law_singleton W _ _).1 ((rooted_iff_iterate ..).2 (by decide)), Z]; norm_num [W]


-- Repeating a prescription under different indices does not affect the event or the cut law.
example : let copies := ⋃ _b ∈ (univ : Finset Bool), direct
    ((law w R)[|copies]).map (cut B) = law w (R ∪ B) := by
  intro copies
  have same : copies = direct := by ext f; simp [copies]
  have positive : law w R copies ≠ 0 := by rw [same, mass]; norm_num
  exact map_cut_cond_family w R B univ (fun _ : Bool ↦ g) (fun _ _ ↦ adm) positive

-- Zero partition is a zero measure, not a probability law or an observed branch.
example : ¬ IsProbabilityMeasure (law (fun _ _ : Fin 2 ↦ (0 : ℝ≥0)) {1}) := by
  rw [law_probability_iff, show ({1} : Finset (Fin 2)) = {0}ᶜ by decide, partition_one_free]
  simp

-- The holding probability is three quarters, but the unique branch has probability one.
-- Leaving its last nonterminal vertex out of the enlarged root set would give one quarter.
example : let W : Fin 2 → Fin 2 → ℝ≥0 := ![![3 / 4, 1 / 4], ![0, 1]]
    law W {1} {f | f 0 = 1} = 1 := by
  let W : Fin 2 → Fin 2 → ℝ≥0 := ![![3 / 4, 1 / 4], ![0, 1]]
  let zpath : Fin (1 + 1) ↪ Fin 2 := Function.Embedding.refl _
  have H := (branch_probability_and_cut W {1} zpath (by decide)
    (by decide : ∀ i : Fin 1, zpath i.castSucc ∉ ({1} : Finset (Fin 2)))).1
  have eq : {f : Fin 2 → Fin 2 | ∀ i : Fin 1, f (zpath i.castSucc) = zpath i.succ} =
      {f | f 0 = 1} := by ext f; simp [Fin.forall_fin_one, zpath]
  have full : {1} ∪ univ.image (fun i : Fin 1 ↦ zpath i.castSucc) = univ := by decide
  change law W {1} _ = 1
  rw [← eq, H, full, partition_univ, show ({1} : Finset (Fin 2)) = {0}ᶜ by decide,
    partition_one_free, show (univ : Finset (Fin 2)).erase 0 = {1} by decide]
  norm_num [Fin.prod_univ_one, W, zpath]

end MathlibExtTest.ForestBranchConditioning
