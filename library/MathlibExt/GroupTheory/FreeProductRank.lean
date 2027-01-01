/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Rank
public import MathlibExt.GroupTheory.WiegoldNormalRank.FreeProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank of a free product

The least number of generators of a finitely generated group is additive over free products: for
finitely generated groups `A` and `B`, `Group.rank (A ∗ B) = Group.rank A + Group.rank B`. This is
the Grushko–Neumann rank formula.

## Main results

* `Group.rank_add_rank_le_card`: a finite set which generates `A ∗ B` has at least
  `Group.rank A + Group.rank B` elements.
* `Group.exists_closure_eq_top_and_card_le_rank_add_rank`: some finite set with at most that many
  elements generates `A ∗ B`.
* `Group.rank_coprod`: the rank formula.

## The proof

The second result is easy. The first one is proved for the free product of a finite family of groups
`G i`, by folding a finite labelled graph. Let `k` be the number of groups and let `S` be a finite
set which generates the free product.

A *state* is a finite set `O` of points with a base point and, for each `i`, a partition of `O` into
parts, a label in `G i` at each point, and a finite subset of `G i` for each part
(`LabelledPartition`). Let `x` and `y` be points of one part with labels `a` and `b`, and let `K` be
the subgroup which the finite subset of that part generates. An element `m` of `G i` *joins* `x` to
`y` if `a * m * b⁻¹ ∈ K`. A path of such steps, for any `i`, spells an element of the free product
(`Path`). The *cost* of a state is the number of elements in the chosen subsets, minus the number of
parts, plus `(k - 1) * |O|`.

* There is a state of cost at most `|S| - 1` with a path from the base point to each point, in which
  a closed path at the base point spells each element of `S` (`exists_state`). As `S` generates the
  free product, paths from the base point to each point then spell all its elements.
* In such a state with two points or more, some path between two distinct points spells `1`. By the
  normal form of the elements of a free product, the element `1` of some `G i` then joins two
  distinct points (`Path.eq_of_one`). Identifying these two keeps the paths and does not raise the
  cost (`exists_glue`).
* So there is such a state with a single point. Its chosen subsets generate the groups `G i`, and
  its cost is the number of their elements minus one (`fold`).

## References

* [I. A. Grushko, *Über die Basen eines freien Produktes von Gruppen*][grushko1940basen] (not read;
  unverified), for the rank formula.
* [B. H. Neumann, *On the Number of Generators of a Free Product*][neumann1943generators] (not read;
  unverified), for the rank formula.
* [J. R. Stallings, *Topology of finite graphs*][stallings1983finitegraphs] (not read; unverified),
  for the method of folding graphs.
-/

open Monoid

namespace FreeProductRank

/-! ### Labelled partitions -/

-- For one group `H`: the part of each point, its label, and a finite subset of `H` for each part.
private structure LabelledPartition (H : Type*) (O : Type) where
  part : O → ℕ
  label : O → H
  gens : ℕ → Finset H

-- The map which identifies `y` with `x`.
private def glue {O : Type} [DecidableEq O] {x y : O} (hxy : x ≠ y) (z : O) : {z : O // z ≠ y} :=
  if h : z = y then ⟨x, hxy⟩ else ⟨z, h⟩

private theorem glue_self {O : Type} [DecidableEq O] {x y : O} (hxy : x ≠ y) :
    glue hxy y = ⟨x, hxy⟩ := by
  simp [glue]

private theorem glue_of_ne {O : Type} [DecidableEq O] {x y z : O} (hxy : x ≠ y) (hz : z ≠ y) :
    glue hxy z = ⟨z, hz⟩ := by
  simp [glue, hz]

namespace LabelledPartition

variable {H : Type*} [Group H] {O : Type}

-- `P.Joins x m y`: the element `m` joins `x` to `y`.
private def Joins (P : LabelledPartition H O) (x : O) (m : H) (y : O) : Prop :=
  P.part x = P.part y ∧
    P.label x * m * (P.label y)⁻¹ ∈ Subgroup.closure (P.gens (P.part x) : Set H)

private theorem Joins.trans {P : LabelledPartition H O} {x y z : O} {m m' : H}
    (h : P.Joins x m y) (h' : P.Joins y m' z) : P.Joins x (m * m') z := by
  refine ⟨h.1.trans h'.1, ?_⟩
  have h₂ := h'.2
  rw [← h.1] at h₂
  convert mul_mem h.2 h₂ using 1
  group

private theorem Joins.symm {P : LabelledPartition H O} {x y : O} {m : H} (h : P.Joins x m y) :
    P.Joins y m⁻¹ x := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1]
  convert inv_mem h.2 using 1
  group

-- The number of chosen elements minus the number of parts.
private noncomputable def cost [Fintype O] (P : LabelledPartition H O) : ℤ :=
  ∑ u ∈ Finset.univ.image P.part, (((P.gens u).card : ℤ) - 1)

/-! ### Identifying two points -/

private theorem closure_gens_le_update (P : LabelledPartition H O) {u : ℕ} {X : Finset H}
    (hX : P.gens u ⊆ X) (v : ℕ) :
    Subgroup.closure (P.gens v : Set H) ≤
      Subgroup.closure (Function.update P.gens u X v : Set H) := by
  refine Subgroup.closure_mono ?_
  by_cases hv : v = u
  · subst hv
    simpa using hX
  · simp [hv]

section Glue

variable [Fintype O] [DecidableEq O] (P : LabelledPartition H O) {x y : O}

-- Two points of one part. The chosen subset gets the element `P.label x * (P.label y)⁻¹`, unless it
-- generates this element already.
private theorem exists_glue_of_part_eq (hxy : x ≠ y) (hc : P.part x = P.part y) :
    ∃ P' : LabelledPartition H {z : O // z ≠ y},
      (∀ z m w, P.Joins z m w → P'.Joins (glue hxy z) m (glue hxy w)) ∧
      P'.cost ≤ P.cost + 1 ∧ (P.Joins x 1 y → P'.cost ≤ P.cost) := by
  classical
  obtain ⟨X, hX, hs, h₁, h₀⟩ : ∃ X : Finset H, P.gens (P.part x) ⊆ X ∧
      P.label x * (P.label y)⁻¹ ∈ Subgroup.closure (X : Set H) ∧
      X.card ≤ (P.gens (P.part x)).card + 1 ∧
      (P.Joins x 1 y → X.card ≤ (P.gens (P.part x)).card) := by
    by_cases hs : P.label x * (P.label y)⁻¹ ∈ Subgroup.closure (P.gens (P.part x) : Set H)
    · exact ⟨_, subset_rfl, hs, by lia, fun _ => le_rfl⟩
    · refine ⟨insert (P.label x * (P.label y)⁻¹) (P.gens (P.part x)), Finset.subset_insert _ _,
        Subgroup.subset_closure (by simp), Finset.card_insert_le _ _, fun h => ?_⟩
      exact absurd (by simpa using h.2) hs
  set gens' : ℕ → Finset H := Function.update P.gens (P.part x) X with hgens'
  have hself : gens' (P.part x) = X := by simp [hgens']
  have hne : ∀ u, u ≠ P.part x → gens' u = P.gens u := fun u hu => by simp [hgens', hu]
  have key : ∀ z, P.part (glue hxy z).1 = P.part z ∧
      P.label (glue hxy z).1 * (P.label z)⁻¹ ∈ Subgroup.closure (gens' (P.part z) : Set H) := by
    intro z
    by_cases hz : z = y
    · subst hz
      rw [glue_self, ← hc, hself]
      exact ⟨rfl, hs⟩
    · rw [glue_of_ne hxy hz]
      exact ⟨rfl, by simp⟩
  have himg : Finset.univ.image (fun z : {z : O // z ≠ y} => P.part z.1) =
      Finset.univ.image P.part := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ => ⟨z.1, hz⟩, fun ⟨z, hz⟩ => ⟨glue hxy z, (key z).1.trans hz⟩⟩
  have hmem : P.part x ∈ Finset.univ.image P.part :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let P' : LabelledPartition H {z : O // z ≠ y} :=
    ⟨fun z => P.part z.1, fun z => P.label z.1, gens'⟩
  have hcost : P'.cost = P.cost + (X.card - (P.gens (P.part x)).card) := by
    simp only [cost, P', himg]
    rw [← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase _ (fun u => ((P.gens u).card : ℤ) - 1) hmem, hself,
      Finset.sum_congr rfl fun u hu => by rw [hne u (Finset.ne_of_mem_erase hu)]]
    ring
  refine ⟨P', fun z m w h => ⟨(key z).1.trans (h.1.trans (key w).1.symm), ?_⟩, ?_, fun h => ?_⟩
  · have hw := (key w).2
    rw [← h.1] at hw
    simp only [P', (key z).1]
    convert mul_mem (mul_mem (key z).2 (P.closure_gens_le_update hX _ h.2)) (inv_mem hw) using 1
    group
  · have : (X.card : ℤ) ≤ (P.gens (P.part x)).card + 1 := mod_cast h₁
    linarith
  · have : (X.card : ℤ) ≤ (P.gens (P.part x)).card := mod_cast h₀ h
    linarith

-- Two points of different parts. The two parts are merged.
private theorem exists_glue_of_part_ne (hxy : x ≠ y) (hc : P.part x ≠ P.part y) :
    ∃ P' : LabelledPartition H {z : O // z ≠ y},
      (∀ z m w, P.Joins z m w → P'.Joins (glue hxy z) m (glue hxy w)) ∧
      P'.cost ≤ P.cost + 1 := by
  classical
  set t : H := P.label x * (P.label y)⁻¹ with ht
  set X : Finset H := P.gens (P.part x) ∪ (P.gens (P.part y)).image (fun h => t * h * t⁻¹)
  set gens' : ℕ → Finset H := Function.update P.gens (P.part x) X with hgens'
  set part' : O → ℕ := fun z => if P.part z = P.part y then P.part x else P.part z with hpart'
  set label' : O → H := fun z => if P.part z = P.part y then t * P.label z else P.label z
    with hlabel'
  have hself : gens' (P.part x) = X := by simp [hgens']
  have hne : ∀ u, u ≠ P.part x → gens' u = P.gens u := fun u hu => by simp [hgens', hu]
  have hconj : ∀ h ∈ Subgroup.closure (P.gens (P.part y) : Set H),
      t * h * t⁻¹ ∈ Subgroup.closure (X : Set H) := by
    intro h hh
    have hle : Subgroup.closure (P.gens (P.part y) : Set H) ≤
        (Subgroup.closure (X : Set H)).comap (MulAut.conj t).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro s hs
      have : t * s * t⁻¹ ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
      exact Subgroup.subset_closure (by simpa using this)
    simpa using hle hh
  have key : ∀ z, part' (glue hxy z).1 = part' z ∧ label' (glue hxy z).1 = label' z := by
    intro z
    by_cases hz : z = y
    · subst hz
      simp [glue_self, hpart', hlabel', hc, ht]
    · simp [glue_of_ne hxy hz]
  have himg : Finset.univ.image (fun z : {z : O // z ≠ y} => part' z.1) =
      (Finset.univ.image P.part).erase (P.part y) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : P.part z.1 = P.part y
      · simpa [hpart', hz] using hc
      · simp [hpart', hz]
    · rintro ⟨hu, z, rfl⟩
      exact ⟨glue hxy z, (key z).1.trans (by simp [hpart', hu])⟩
  have hmemy : P.part y ∈ Finset.univ.image P.part :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmemx : P.part x ∈ (Finset.univ.image P.part).erase (P.part y) :=
    Finset.mem_erase.2 ⟨hc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨⟨fun z => part' z.1, fun z => label' z.1, gens'⟩, fun z m w h => ⟨?_, ?_⟩, ?_⟩
  · have : part' z = part' w := by simp only [hpart', h.1]
    exact (key z).1.trans (this.trans (key w).1.symm)
  · simp only [(key z).1, (key z).2, (key w).2]
    by_cases hz : P.part z = P.part y
    · have hw : P.part w = P.part y := h.1.symm.trans hz
      have h₂ := h.2
      rw [hz] at h₂
      have h₃ := hconj _ h₂
      have e : t * (P.label z * m * (P.label w)⁻¹) * t⁻¹ =
          t * P.label z * m * (t * P.label w)⁻¹ := by group
      rw [e] at h₃
      simpa only [hpart', hlabel', hz, hw, ite_true, hself] using h₃
    · have hw : ¬ P.part w = P.part y := fun hw => hz (h.1.trans hw)
      simpa only [hpart', hlabel', hz, hw, ite_false] using
        P.closure_gens_le_update Finset.subset_union_left _ h.2
  · simp only [cost, himg]
    rw [← Finset.add_sum_erase _ _ hmemx,
      ← Finset.add_sum_erase _ (fun u => ((P.gens u).card : ℤ) - 1) hmemy,
      ← Finset.add_sum_erase _ (fun u => ((P.gens u).card : ℤ) - 1) hmemx, hself,
      Finset.sum_congr rfl fun u hu => by rw [hne u (Finset.ne_of_mem_erase hu)]]
    have : (X.card : ℤ) ≤ (P.gens (P.part x)).card + (P.gens (P.part y)).card :=
      mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    linarith

-- Two points can be identified so that all elements still join what they joined. This costs at most
-- one, and nothing if the element `1` joins the two points.
private theorem exists_glue (hxy : x ≠ y) :
    ∃ P' : LabelledPartition H {z : O // z ≠ y},
      (∀ z m w, P.Joins z m w → P'.Joins (glue hxy z) m (glue hxy w)) ∧
      P'.cost ≤ P.cost + 1 ∧ (P.Joins x 1 y → P'.cost ≤ P.cost) := by
  by_cases hc : P.part x = P.part y
  · exact P.exists_glue_of_part_eq hxy hc
  · obtain ⟨P', h₁, h₂⟩ := P.exists_glue_of_part_ne hxy hc
    exact ⟨P', h₁, h₂, fun h => absurd h.1 hc⟩

end Glue

/-! ### Adding a point -/

-- A new point in the part of `x`, such that `m` joins `x` to it.
private def addSame (P : LabelledPartition H O) (x : O) (m : H) :
    LabelledPartition H (Option O) :=
  ⟨fun z => z.elim (P.part x) P.part, fun z => z.elim (P.label x * m) P.label, P.gens⟩

-- A new point in a new part `u`.
private def addNew (P : LabelledPartition H O) (u : ℕ) : LabelledPartition H (Option O) :=
  ⟨fun z => z.elim u P.part, fun z => z.elim 1 P.label, Function.update P.gens u ∅⟩

private theorem joins_addSame (P : LabelledPartition H O) (x : O) (m : H) :
    (P.addSame x m).Joins (some x) m none :=
  ⟨rfl, by simp [addSame]⟩

private theorem cost_addSame [Fintype O] (P : LabelledPartition H O) (x : O) (m : H) :
    (P.addSame x m).cost = P.cost := by
  have : Finset.univ.image (P.addSame x m).part = Finset.univ.image P.part := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, addSame]
    exact ⟨fun ⟨z, hz⟩ => z.casesOn (fun hz => ⟨x, hz⟩) (fun z hz => ⟨z, hz⟩) hz,
      fun ⟨z, hz⟩ => ⟨some z, hz⟩⟩
  rw [cost, this]
  rfl

private theorem Joins.addNew {P : LabelledPartition H O} {u : ℕ} (hu : ∀ z, P.part z ≠ u)
    {z w : O} {m : H} (h : P.Joins z m w) : (P.addNew u).Joins (some z) m (some w) :=
  ⟨h.1, by simpa [LabelledPartition.addNew, hu z] using h.2⟩

private theorem cost_addNew [Fintype O] (P : LabelledPartition H O) {u : ℕ}
    (hu : ∀ z, P.part z ≠ u) : (P.addNew u).cost = P.cost - 1 := by
  have hnot : u ∉ Finset.univ.image P.part := by simpa using hu
  have himg : Finset.univ.image (P.addNew u).part = insert u (Finset.univ.image P.part) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, addNew, Finset.mem_insert]
    constructor
    · rintro ⟨_ | z, hz⟩
      · exact Or.inl hz.symm
      · exact Or.inr ⟨z, hz⟩
    · rintro (rfl | ⟨z, hz⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some z, hz⟩
  have hs : ∀ v ∈ Finset.univ.image P.part,
      (((P.addNew u).gens v).card : ℤ) - 1 = (P.gens v).card - 1 := by
    intro v hv
    have : v ≠ u := fun h => hnot (h ▸ hv)
    simp [addNew, this]
  rw [cost, himg, Finset.sum_insert hnot, Finset.sum_congr rfl hs, cost]
  simp only [addNew, Function.update_self, Finset.card_empty]
  ring

end LabelledPartition

/-! ### Paths and reduced words -/

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {O : Type}

-- `Path P x g y`: some path from `x` to `y` spells the element `g` of the free product.
private inductive Path (P : ∀ i, LabelledPartition (G i) O) : O → CoprodI G → O → Prop
  | refl (x : O) : Path P x 1 x
  | step {i : ι} {x y z : O} {m : G i} {g : CoprodI G} :
      (P i).Joins x m y → Path P y g z → Path P x (CoprodI.of m * g) z

namespace Path

variable {P : ∀ i, LabelledPartition (G i) O}

private theorem single {i : ι} {x y : O} {m : G i} (h : (P i).Joins x m y) :
    Path P x (CoprodI.of m) y := by
  simpa using step h (refl y)

private theorem trans {x y z : O} {g h : CoprodI G} (h₁ : Path P x g y) (h₂ : Path P y h z) :
    Path P x (g * h) z := by
  induction h₁ with
  | refl x => simpa using h₂
  | step h _ ih =>
    rw [mul_assoc]
    exact step h (ih h₂)

private theorem symm {x y : O} {g : CoprodI G} (h : Path P x g y) : Path P y g⁻¹ x := by
  induction h with
  | refl x =>
    rw [inv_one]
    exact refl x
  | step h _ ih =>
    rw [mul_inv_rev, ← map_inv]
    exact ih.trans (single h.symm)

private theorem map {O' : Type} {P' : ∀ i, LabelledPartition (G i) O'} (j : O → O')
    (hj : ∀ i z m w, (P i).Joins z m w → (P' i).Joins (j z) m (j w)) {x y : O} {g : CoprodI G}
    (h : Path P x g y) : Path P' (j x) g (j y) := by
  induction h with
  | refl x => exact refl _
  | step h _ ih => exact step (hj _ _ _ _ h) ih

end Path

-- `PathAlong P x L y`: some path from `x` to `y` spells the letters of `L` one by one.
private def PathAlong (P : ∀ i, LabelledPartition (G i) O) : O → List (Σ i, G i) → O → Prop
  | x, [], z => x = z
  | x, l :: L, z => ∃ y, (P l.1).Joins x l.2 y ∧ PathAlong P y L z

-- If `m` joins `x` to `y`, then a path from `y` along a reduced word gives a path from `x` along
-- the reduced word of the product with `m`.
private theorem PathAlong.smul [DecidableEq ι] [∀ i, DecidableEq (G i)]
    {P : ∀ i, LabelledPartition (G i) O} (hP : ∀ i x y, (P i).Joins x 1 y → x = y) {i : ι}
    {m : G i} {x y z : O} (h : (P i).Joins x m y) (w : CoprodI.Word G)
    (hw : PathAlong P y w.toList z) : PathAlong P x (CoprodI.of m • w).toList z := by
  rw [CoprodI.Word.of_smul_def]
  have e : CoprodI.Word.rcons (CoprodI.Word.equivPair i w) = w :=
    (CoprodI.Word.equivPair i).symm_apply_apply w
  generalize CoprodI.Word.equivPair i w = p at e ⊢
  subst e
  obtain ⟨a, t, ht⟩ := p
  unfold CoprodI.Word.rcons at hw ⊢
  dsimp only at hw ⊢
  by_cases ha : a = 1
  · rw [dite_eq_left ha] at hw
    subst ha
    by_cases hm : m = 1
    · subst hm
      rw [dite_eq_left (mul_one 1), hP _ _ _ h]
      exact hw
    · rw [dite_eq_right (by simpa using hm)]
      exact ⟨y, by simpa using h, hw⟩
  · rw [dite_eq_right ha] at hw
    obtain ⟨y', h', hw⟩ := hw
    have h₂ : (P i).Joins x (m * a) y' := h.trans h'
    by_cases hm : m * a = 1
    · rw [dite_eq_left hm]
      rw [hm] at h₂
      rw [hP _ _ _ h₂]
      exact hw
    · rw [dite_eq_right hm]
      exact ⟨y', h₂, hw⟩

-- If `1` joins no two distinct points in any factor, then no path between two of them spells `1`.
private theorem Path.eq_of_one {P : ∀ i, LabelledPartition (G i) O}
    (hP : ∀ i x y, (P i).Joins x 1 y → x = y) {x z : O} (h : Path P x 1 z) : x = z := by
  classical
  have key : ∀ {x z : O} {g : CoprodI G}, Path P x g z →
      PathAlong P x (g • (CoprodI.Word.empty : CoprodI.Word G)).toList z := by
    intro x z g h
    induction h with
    | refl x =>
      rw [one_smul]
      rfl
    | step h _ ih =>
      rw [mul_smul]
      exact PathAlong.smul hP h _ ih
  have := key h
  rwa [one_smul] at this

/-! ### Folding -/

variable [Fintype ι]

-- The cost of a state.
private noncomputable def totalCost [Fintype O] (P : ∀ i, LabelledPartition (G i) O) : ℤ :=
  ∑ i, (P i).cost + ((Fintype.card ι : ℤ) - 1) * Fintype.card O

private theorem card_ne [Fintype O] [DecidableEq O] (y : O) :
    (Fintype.card {z : O // z ≠ y} : ℤ) = Fintype.card O - 1 := by
  have h₁ : Fintype.card {z : O // z ≠ y} = Fintype.card O - 1 := by simp
  have h₂ : 0 < Fintype.card O := Fintype.card_pos_iff.2 ⟨y⟩
  lia

private theorem exists_glue [Fintype O] [DecidableEq O] (P : ∀ i, LabelledPartition (G i) O)
    {x y : O} (hxy : x ≠ y) :
    ∃ P' : ∀ i, LabelledPartition (G i) {z : O // z ≠ y},
      (∀ i z m w, (P i).Joins z m w → (P' i).Joins (glue hxy z) m (glue hxy w)) ∧
      totalCost P' ≤ totalCost P + 1 ∧
      ((∃ i, (P i).Joins x 1 y) → totalCost P' ≤ totalCost P) := by
  classical
  choose P' h₁ h₂ h₃ using fun i => (P i).exists_glue hxy
  refine ⟨P', h₁, ?_, fun ⟨i₀, hi₀⟩ => ?_⟩
  · have : ∑ i, (P' i).cost ≤ ∑ i, ((P i).cost + 1) := Finset.sum_le_sum fun i _ => h₂ i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    rw [totalCost, totalCost, card_ne]
    linarith
  · have : ∑ i, (P' i).cost ≤ ∑ i, ((P i).cost + (1 - if i = i₀ then 1 else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simpa using h₃ i hi₀
      · simpa [hi] using h₂ i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [totalCost, totalCost, card_ne]
    linarith

-- In a state with a single point, the chosen subsets generate the factors.
private theorem fold_subsingleton [Fintype O] (P : ∀ i, LabelledPartition (G i) O) (x₀ : O)
    (hsub : ∀ z, z = x₀) (hfull : ∀ g, Path P x₀ g x₀) :
    ∃ T : ∀ i, Finset (G i), (∀ i, Subgroup.closure (T i : Set (G i)) = ⊤) ∧
      ∑ i, ((T i).card : ℤ) ≤ totalCost P + 1 := by
  classical
  refine ⟨fun i => (P i).gens ((P i).part x₀), fun i => ?_, ?_⟩
  · -- project the free product onto the factor `G i`
    have key : ∀ {x z : O} {g : CoprodI G}, Path P x g z →
        (P i).label x₀ * CoprodI.lift (Pi.mulSingle i (MonoidHom.id (G i))) g *
          ((P i).label x₀)⁻¹ ∈ Subgroup.closure ((P i).gens ((P i).part x₀) : Set (G i)) := by
      intro x z g h
      induction h with
      | refl x => simp
      | @step j x y z m g h _ ih =>
        rw [map_mul, CoprodI.lift_of]
        by_cases hj : j = i
        · subst hj
          have h₂ := h.2
          rw [hsub x, hsub y] at h₂
          simp only [Pi.mulSingle_eq_same, MonoidHom.id_apply]
          convert mul_mem h₂ ih using 1
          group
        · have : (Pi.mulSingle i (MonoidHom.id (G i)) : ∀ j, G j →* G i) j = 1 :=
            Pi.mulSingle_eq_of_ne hj _
          rw [this]
          simpa using ih
    rw [eq_top_iff]
    intro h _
    have := key (hfull (CoprodI.of (((P i).label x₀)⁻¹ * h * (P i).label x₀)))
    rw [CoprodI.lift_of, Pi.mulSingle_eq_same, MonoidHom.id_apply] at this
    convert this using 1
    group
  · have h₁ : Fintype.card O = 1 := Fintype.card_eq_one_iff.2 ⟨x₀, hsub⟩
    have h₂ : ∀ i, (P i).cost = ((P i).gens ((P i).part x₀)).card - 1 := by
      intro i
      have : Finset.univ.image (P i).part = {(P i).part x₀} := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨z, hz⟩ => by rw [← hz, hsub z], fun hu => ⟨x₀, hu.symm⟩⟩
      rw [LabelledPartition.cost, this, Finset.sum_singleton]
    rw [totalCost, h₁, Finset.sum_congr rfl fun i _ => h₂ i, Finset.sum_sub_distrib]
    simp

-- Points are identified until a single one is left.
private theorem fold (n : ℕ) : ∀ (O : Type) [Fintype O] (P : ∀ i, LabelledPartition (G i) O)
    (x₀ : O), Fintype.card O = n → (∀ z g, Path P x₀ g z) →
    ∃ T : ∀ i, Finset (G i), (∀ i, Subgroup.closure (T i : Set (G i)) = ⊤) ∧
      ∑ i, ((T i).card : ℤ) ≤ totalCost P + 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro O _ P x₀ hn hfull
  by_cases hsub : ∀ z, z = x₀
  · exact fold_subsingleton P x₀ hsub (hfull x₀)
  · push Not at hsub
    obtain ⟨z, hz⟩ := hsub
    obtain ⟨i, x, y, hjoins, hxy⟩ : ∃ i x y, (P i).Joins x 1 y ∧ x ≠ y := by
      by_contra! hno
      exact hz (Path.eq_of_one hno (hfull z 1)).symm
    obtain ⟨P', h₁, -, h₃⟩ := exists_glue P hxy
    have hcard : Fintype.card {z : O // z ≠ y} < n :=
      hn ▸ Fintype.card_subtype_lt (x := y) (by simp)
    obtain ⟨T, hT, hle⟩ := ihn _ hcard _ P' (glue hxy x₀) rfl fun z' g => by
      simpa only [glue_of_ne hxy z'.2] using (hfull z'.1 g).map (glue hxy) h₁
    exact ⟨T, hT, hle.trans (by linarith [h₃ ⟨i, hjoins⟩])⟩

/-! ### The initial state -/

-- A path from a given point which spells a given element can be added at no cost.
private theorem exists_path (g : CoprodI G) :
    ∀ (O : Type) [Fintype O] (P : ∀ i, LabelledPartition (G i) O) (x : O),
    ∃ (O' : Type) (_ : Fintype O') (P' : ∀ i, LabelledPartition (G i) O') (j : O → O') (y : O'),
      (∀ i z m w, (P i).Joins z m w → (P' i).Joins (j z) m (j w)) ∧ Path P' (j x) g y ∧
      (∀ z', ∃ z h, Path P' (j z) h z') ∧ totalCost P' ≤ totalCost P := by
  classical
  induction g using CoprodI.induction_on with
  | one =>
    intro O _ P x
    exact ⟨O, inferInstance, P, id, x, fun _ _ _ _ h => h, .refl x, fun z => ⟨z, 1, .refl z⟩,
      le_rfl⟩
  | of i m =>
    intro O _ P x
    choose u hu using fun k => Infinite.exists_notMem_finset (Finset.univ.image (P k).part)
    have hu' : ∀ k z, (P k).part z ≠ u k := fun k z h =>
      hu k (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    let P' : ∀ k, LabelledPartition (G k) (Option O) := fun k =>
      if h : k = i then (P k).addSame x (h ▸ m) else (P k).addNew (u k)
    have hsame : P' i = (P i).addSame x m := by simp [P']
    have hnew : ∀ k, k ≠ i → P' k = (P k).addNew (u k) := fun k hk => by simp [P', hk]
    have hjoins : ∀ k z m w, (P k).Joins z m w → (P' k).Joins (some z) m (some w) := by
      intro k z m' w h
      by_cases hk : k = i
      · subst hk
        rw [hsame]
        exact h
      · rw [hnew k hk]
        exact h.addNew (hu' k)
    have hx : Path P' (some x) (CoprodI.of m) none :=
      .single (hsame ▸ (P i).joins_addSame x m)
    have hcost : ∀ k, (P' k).cost = (P k).cost - (1 - if k = i then 1 else 0) := by
      intro k
      by_cases hk : k = i
      · subst hk
        rw [hsame, LabelledPartition.cost_addSame]
        simp
      · rw [hnew k hk, LabelledPartition.cost_addNew _ (hu' k)]
        simp [hk]
    refine ⟨Option O, inferInstance, P', some, none, hjoins, hx, ?_, ?_⟩
    · rintro (_ | z)
      · exact ⟨x, _, hx⟩
      · exact ⟨z, 1, .refl _⟩
    · rw [totalCost, totalCost, Finset.sum_congr rfl fun k _ => hcost k, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Fintype.card_option]
      push_cast
      linarith
  | mul g h ihg ihh =>
    intro O _ P x
    obtain ⟨O₁, _, P₁, j₁, y₁, hj₁, hp₁, hc₁, ht₁⟩ := ihg O P x
    obtain ⟨O₂, _, P₂, j₂, y₂, hj₂, hp₂, hc₂, ht₂⟩ := ihh O₁ P₁ y₁
    refine ⟨O₂, inferInstance, P₂, j₂ ∘ j₁, y₂, fun i z m w h => hj₂ _ _ _ _ (hj₁ _ _ _ _ h),
      (hp₁.map j₂ hj₂).trans hp₂, fun z' => ?_, ht₂.trans ht₁⟩
    obtain ⟨z₁, h₁, hz₁⟩ := hc₂ z'
    obtain ⟨z, h₀, hz⟩ := hc₁ z₁
    exact ⟨z, _, (hz.map j₂ hj₂).trans hz₁⟩

-- The initial state, with a loop for each element of `S`.
private theorem exists_state (S : Finset (CoprodI G)) :
    ∃ (O : Type) (_ : Fintype O) (P : ∀ i, LabelledPartition (G i) O) (x₀ : O),
      (∀ z, ∃ g, Path P x₀ g z) ∧ (∀ s ∈ S, Path P x₀ s x₀) ∧ totalCost P ≤ S.card - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun i => ⟨fun _ => 0, fun _ => 1, fun _ => ∅⟩, (),
      fun _ => ⟨1, .refl _⟩, by simp, ?_⟩
    simp [totalCost, LabelledPartition.cost]
  | insert s S hs ih =>
    obtain ⟨O, _, P, x₀, hconn, hloop, hcost⟩ := ih
    obtain ⟨O₁, _, P₁, j, y, hj, hp, hc, ht⟩ := exists_path s O P x₀
    have hconn₁ : ∀ z, ∃ g, Path P₁ (j x₀) g z := by
      intro z'
      obtain ⟨z, h, hz⟩ := hc z'
      obtain ⟨g, hg⟩ := hconn z
      exact ⟨_, (hg.map j hj).trans hz⟩
    have hloop₁ : ∀ s ∈ S, Path P₁ (j x₀) s (j x₀) := fun s hs => (hloop s hs).map j hj
    have hcard : ((insert s S).card : ℤ) = S.card + 1 := mod_cast Finset.card_insert_of_notMem hs
    by_cases hy : j x₀ = y
    · refine ⟨O₁, inferInstance, P₁, j x₀, hconn₁, ?_, by linarith⟩
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨by simpa only [← hy] using hp, hloop₁⟩
    · -- close the new path up to a loop
      obtain ⟨P₂, h₁, h₂, -⟩ := exists_glue P₁ hy
      refine ⟨_, inferInstance, P₂, glue hy (j x₀), fun z' => ?_, ?_, by linarith⟩
      · obtain ⟨g, hg⟩ := hconn₁ z'.1
        exact ⟨g, by simpa only [glue_of_ne hy z'.2] using hg.map (glue hy) h₁⟩
      · refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun s hs => (hloop₁ s hs).map (glue hy) h₁⟩
        have := hp.map (glue hy) h₁
        rwa [glue_self hy, ← glue_of_ne hy hy] at this

-- The lower bound for a finite family of groups.
private theorem exists_closure_eq_top_and_sum_card_le (S : Finset (CoprodI G))
    (hS : Subgroup.closure (S : Set (CoprodI G)) = ⊤) :
    ∃ T : ∀ i, Finset (G i), (∀ i, Subgroup.closure (T i : Set (G i)) = ⊤) ∧
      ∑ i, (T i).card ≤ S.card := by
  obtain ⟨O, _, P, x₀, hconn, hloop, hcost⟩ := exists_state S
  let L : Subgroup (CoprodI G) :=
    { carrier := {g | Path P x₀ g x₀}
      one_mem' := .refl x₀
      mul_mem' := fun ha hb => ha.trans hb
      inv_mem' := fun ha => ha.symm }
  have hL : L = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    exact hloop
  have hfull : ∀ z g, Path P x₀ g z := by
    intro z g
    obtain ⟨h, hh⟩ := hconn z
    have h₁ : g * h⁻¹ ∈ L := hL ▸ Subgroup.mem_top _
    simpa using Path.trans h₁ hh
  obtain ⟨T, hT, hle⟩ := fold _ O P x₀ rfl hfull
  refine ⟨T, hT, ?_⟩
  have h : ((∑ i, (T i).card : ℕ) : ℤ) ≤ S.card := by
    rw [Nat.cast_sum]
    linarith
  exact mod_cast h

/-! ### Two factors as a family -/

universe u v

-- The two-member family `A`, `B`, in a common universe.
private abbrev Two (A : Type u) (B : Type v) : Bool → Type max u v :=
  fun i => Bool.rec (ULift.{u} B) (ULift.{v} A) i

private instance instGroupTwo (A : Type u) (B : Type v) [Group A] [Group B] :
    ∀ i, Group (Two A B i)
  | true => inferInstanceAs (Group (ULift.{v} A))
  | false => inferInstanceAs (Group (ULift.{u} B))

private def coprodEquivCoprodI (A : Type u) (B : Type v) [Group A] [Group B] :
    Coprod A B ≃* CoprodI (Two A B) :=
  MonoidHom.toMulEquiv
    (Coprod.lift
      ((CoprodI.of (M := Two A B) (i := true)).comp MulEquiv.ulift.symm.toMonoidHom)
      ((CoprodI.of (M := Two A B) (i := false)).comp MulEquiv.ulift.symm.toMonoidHom))
    (CoprodI.lift fun i => match i with
      | true => (Coprod.inl : A →* Coprod A B).comp MulEquiv.ulift.toMonoidHom
      | false => (Coprod.inr : B →* Coprod A B).comp MulEquiv.ulift.toMonoidHom)
    (by ext x <;> rfl)
    (by ext i x; cases i <;> rfl)

private theorem exists_closure_eq_top_of_mulEquiv {K L : Type*} [Group K] [Group L] (e : K ≃* L)
    {S : Finset K} (hS : Subgroup.closure (S : Set K) = ⊤) :
    ∃ S' : Finset L, Subgroup.closure (S' : Set L) = ⊤ ∧ S'.card ≤ S.card := by
  classical
  refine ⟨S.image e, ?_, Finset.card_image_le⟩
  have h := MonoidHom.map_closure e.toMonoidHom (S : Set K)
  rw [hS, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at h
  rw [Finset.coe_image]
  exact h.symm

end FreeProductRank

/-! ### The rank formula -/

namespace Group

open FreeProductRank

universe u v

variable {A : Type u} {B : Type v} [Group A] [Group B] [Group.FG A] [Group.FG B]

open Monoid.Coprod

/-- **Lower bound on the size of every finite generating set of a free product.** Let $A$ and $B$ be
finitely generated groups, and write $r(G)$ for the least size of a generating set of a finitely
generated group $G$. Every finite generating set $S$ of the free product $A \ast B$ satisfies

$$r(A) + r(B) \le |S|.$$

Either or both factors may be trivial, with rank zero. This is one direction of the Grushko–Neumann
rank formula, `Group.rank_coprod`. -/
public theorem rank_add_rank_le_card (S : Finset (A ∗ B))
    (hS : Subgroup.closure (S : Set (A ∗ B)) = ⊤) :
    Group.rank A + Group.rank B ≤ S.card := by
  obtain ⟨S', hS', hle'⟩ := exists_closure_eq_top_of_mulEquiv (coprodEquivCoprodI A B) hS
  obtain ⟨T, hT, hle⟩ := exists_closure_eq_top_and_sum_card_le S' hS'
  obtain ⟨X, hX, hXle⟩ :=
    exists_closure_eq_top_of_mulEquiv (MulEquiv.ulift : ULift.{v} A ≃* A) (hT true)
  obtain ⟨Y, hY, hYle⟩ :=
    exists_closure_eq_top_of_mulEquiv (MulEquiv.ulift : ULift.{u} B ≃* B) (hT false)
  rw [Fintype.sum_bool] at hle
  calc Group.rank A + Group.rank B ≤ X.card + Y.card :=
        add_le_add (Group.rank_le hX) (Group.rank_le hY)
    _ ≤ (T true).card + (T false).card := add_le_add hXle hYle
    _ ≤ S.card := hle.trans hle'

variable (A B) in
/-- **Upper bound on the number of generators of a free product.** Let $A$ and $B$ be finitely
generated groups, and write $r(G)$ for the least size of a generating set of a finitely generated
group $G$. The free product $A \ast B$ has a finite generating set $S$ with

$$|S| \le r(A) + r(B).$$

Either or both factors may be trivial, with rank zero. This is one direction of the Grushko–Neumann
rank formula, `Group.rank_coprod`. -/
public theorem exists_closure_eq_top_and_card_le_rank_add_rank :
    ∃ S : Finset (A ∗ B), Subgroup.closure (S : Set (A ∗ B)) = ⊤ ∧
      S.card ≤ Group.rank A + Group.rank B := by
  classical
  obtain ⟨X, hX, hX'⟩ := Group.rank_spec A
  obtain ⟨Y, hY, hY'⟩ := Group.rank_spec B
  refine ⟨X.image inl ∪ Y.image inr, ?_, ?_⟩
  · rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Subgroup.closure_union,
      ← MonoidHom.map_closure, ← MonoidHom.map_closure, hX', hY', ← MonoidHom.range_eq_map,
      ← MonoidHom.range_eq_map, range_inl_sup_range_inr]
  · rw [← hX, ← hY]
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

variable (A B) in
/-- **Grushko–Neumann rank formula.** Let $A$ and $B$ be finitely generated groups, and write $r(G)$
for the least size of a generating set of a finitely generated group $G$. Their free product
$A \ast B$ is finitely generated and

$$r(A \ast B) = r(A) + r(B).$$

Source: [I. A. Grushko, *Über die Basen eines freien Produktes von Gruppen*][grushko1940basen] (not
read; unverified) and [B. H. Neumann, *On the Number of Generators of a Free
Product*][neumann1943generators] (not read; unverified). Formalized here by folding a finite
labelled graph; for the method of folding, see [J. R. Stallings, *Topology of finite
graphs*][stallings1983finitegraphs] (not read; unverified). -/
public theorem rank_coprod : Group.rank (A ∗ B) = Group.rank A + Group.rank B := by
  apply le_antisymm
  · obtain ⟨S, hS, hle⟩ := exists_closure_eq_top_and_card_le_rank_add_rank A B
    exact (Group.rank_le hS).trans hle
  · obtain ⟨S, hcard, hS⟩ := Group.rank_spec (A ∗ B)
    exact (rank_add_rank_le_card S hS).trans hcard.le

end Group
