/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.AlternatingFullGroup
import Mathlib.Tactic.FinCases

/-! # Restricting tower cycles to clopen pieces

The permutation on a clopen disjoint union of bases is the product of the permutations
on the pieces. Compactness then turns membership on sufficiently small clopen pieces into
membership of the whole tower cycle.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

variable {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X}

/-- A clopen tower three-cycle as an element of the alternating full group. -/
@[expose] noncomputable def TripleTower.gen (t : TripleTower T) : alternatingFullGroup T :=
  ⟨t.cycle, t.cycle_mem⟩

/-- Restrict a tower to a clopen subset of its original base, keeping both times unchanged. -/
@[expose] def TripleTower.restrict (t : TripleTower T) (V : Set X) (hc : IsClopen V)
    (hv : V ⊆ t.base) : TripleTower T where
  base := V
  clopen := hc
  a := t.a
  b := t.b
  disjA := t.disjA.mono hv (image_mono hv)
  disjB := t.disjB.mono hv (image_mono hv)
  disjAB := t.disjAB.mono (image_mono hv) (image_mono hv)

private def point (t : TripleTower T) (x : X) (i : Fin 3) : X :=
  if i = 0 then x else if i = 1 then (T ^ t.a) x else (T ^ t.b) x

private theorem restricted_point (t : TripleTower T) (V : Set X) (hc : IsClopen V)
    (hv : V ⊆ t.base) {x : X} (hx : x ∈ t.base) (i : Fin 3) [Decidable (x ∈ V)] :
    (t.restrict V hc hv).cycle.val (point t x i) = point t x (if x ∈ V then i + 1 else i) := by
  let r := t.restrict V hc hv
  by_cases hu : x ∈ V
  · have hp : x ∈ r.base := hu
    simp only [hu, ↓reduceIte]
    fin_cases i
    · exact r.cycle_base hp
    · exact r.cycle_middle hp
    · exact r.cycle_top hp
  · simp only [hu, ↓reduceIte]
    have ha := mem_image_of_mem (T ^ t.a) hx
    have hb := mem_image_of_mem (T ^ t.b) hx
    have miss (f : X ≃ₜ X) : f x ∉ f '' V := fun ⟨y, hy, he⟩ => hu (f.injective he ▸ hy)
    fin_cases i
    · exact r.cycle_outside hu (fun h => disjoint_left.mp t.disjA hx (image_mono hv h))
        (fun h => disjoint_left.mp t.disjB hx (image_mono hv h))
    · exact r.cycle_outside (fun h => disjoint_right.mp t.disjA ha (hv h)) (miss _)
        (fun h => disjoint_left.mp t.disjAB ha (image_mono hv h))
    · exact r.cycle_outside (fun h => disjoint_right.mp t.disjB hb (hv h))
        (fun h => disjoint_right.mp t.disjAB hb (image_mono hv h)) (miss _)

/-- On disjoint clopen subsets of one tower base, the individual cycles multiply to the
cycle on their union, with the same two return times. -/
theorem TripleTower.gen_union (t : TripleTower T) {V W : Set X} (hcV : IsClopen V)
    (hcW : IsClopen W) (hV : V ⊆ t.base) (hW : W ⊆ t.base) (hd : Disjoint V W) :
    (t.restrict (V ∪ W) (hcV.union hcW) (union_subset hV hW)).gen =
      (t.restrict V hcV hV).gen * (t.restrict W hcW hW).gen := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  let P (x : X) := (t.restrict (V ∪ W) (hcV.union hcW) (union_subset hV hW)).cycle.val x
  let Q (x : X) := (t.restrict V hcV hV).cycle.val ((t.restrict W hcW hW).cycle.val x)
  change P z = Q z
  have lev {x : X} (hx : x ∈ t.base) (i : Fin 3) : P (point t x i) = Q (point t x i) := by
    dsimp only [P, Q]
    rw [restricted_point t _ _ _ hx, restricted_point t W _ _ hx, restricted_point t V _ _ hx]
    by_cases h : x ∈ W
    · simp [h, disjoint_right.mp hd h]
    · by_cases h' : x ∈ V <;> simp [h, h']
  by_cases h₀ : z ∈ t.base
  · exact lev h₀ 0
  by_cases h₁ : z ∈ (T ^ t.a) '' t.base
  · obtain ⟨x, hx, rfl⟩ := h₁
    exact lev hx 1
  by_cases h₂ : z ∈ (T ^ t.b) '' t.base
  · obtain ⟨x, hx, rfl⟩ := h₂
    exact lev hx 2
  have out (S : Set X) (hc : IsClopen S) (hs : S ⊆ t.base) :
      (t.restrict S hc hs).cycle.val z = z := (t.restrict S hc hs).cycle_outside
        (fun h => h₀ (hs h)) (fun h => h₁ (image_mono hs h)) (fun h => h₂ (image_mono hs h))
  dsimp only [P, Q]
  rw [out, out W, out V]

private theorem gen_empty (t : TripleTower T) :
    (t.restrict ∅ isClopen_empty (empty_subset _)).gen = 1 := by
  have h := t.gen_union isClopen_empty isClopen_empty (empty_subset _) (empty_subset _)
    (disjoint_bot_left : Disjoint (∅ : Set X) ∅)
  simp only [empty_union] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- In a compact space, if a tower base is covered by clopen neighborhoods on every clopen
subpiece of which the restricted generator belongs to `H`, the generator itself belongs to `H`. -/
theorem TripleTower.gen_mem_of_local [CompactSpace X] (t : TripleTower T)
    (H : Subgroup (alternatingFullGroup T))
    (localPieces : ∀ x ∈ t.base, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ t.base ∧
      ∀ (W : Set X) (hw : IsClopen W), W ⊆ V → ∀ hs : W ⊆ t.base, (t.restrict W hw hs).gen ∈ H) :
    t.gen ∈ H := by
  classical
  choose V hc hx hu hg using fun x : t.base => localPieces x x.property
  obtain ⟨F, hF⟩ := t.clopen.1.isCompact.elim_finite_subcover V (fun x => (hc x).2)
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  have hcl (S : Finset t.base) : IsClopen (⋃ i ∈ S, V i) :=
    isClopen_biInter_finset (s := S) (f := fun i => (V i)ᶜ) (fun i _ => (hc i).compl) |>.compl |>
      fun h => by simpa using h
  have sub (S : Finset t.base) : (⋃ i ∈ S, V i) ⊆ t.base := iUnion₂_subset fun i _ => hu i
  have piece (S : Finset t.base) : (t.restrict _ (hcl S) (sub S)).gen ∈ H := by
    induction S using Finset.induction_on with
    | empty => simp [gen_empty]
    | @insert i S _ ih =>
      let A := ⋃ j ∈ S, V j
      let B := V i \ A
      have cb : IsClopen B := (hc i).diff (hcl S)
      have sb : B ⊆ t.base := fun y hy => hu i hy.1
      have eq : (⋃ j ∈ insert i S, V j) = B ∪ A := by ext y; simp [B, A]
      have hu' := t.gen_union cb (hcl S) sb (sub S) (Set.disjoint_sdiff_left : Disjoint B A)
      have hm := H.mul_mem (hg i B cb (fun _ hy => hy.1) sb) ih
      rw [← hu'] at hm
      simpa only [eq] using hm
  have e : (⋃ i ∈ F, V i) = t.base := Subset.antisymm (sub F) hF
  have hm := piece F
  simp only [e] at hm
  exact hm

/-- A tower generator belongs to `H` if its base has a finite partition into clopen pieces
whose restricted generators belong to `H`. -/
theorem TripleTower.gen_mem_of_partition (t : TripleTower T) (H : Subgroup (alternatingFullGroup T))
    (F : Finset (Set X)) (cover : (⋃ V ∈ F, V) = t.base) (hc : ∀ V ∈ F, IsClopen V)
    (sep : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
    (mem : ∀ V, (hv : V ∈ F) → ∀ hs : V ⊆ t.base, (t.restrict V (hc V hv) hs).gen ∈ H) :
    t.gen ∈ H := by
  classical
  have hsub (S : Finset (Set X)) (hs : S ⊆ F) : (⋃ V ∈ S, V) ⊆ t.base := by
    rw [← cover]; exact iUnion₂_mono' fun V hV => ⟨V, hs hV, Subset.rfl⟩
  have hcl (S : Finset (Set X)) (hs : S ⊆ F) : IsClopen (⋃ V ∈ S, V) :=
    isClopen_biUnion_finset fun V hV => hc V (hs hV)
  have piece (S : Finset (Set X)) (hs : S ⊆ F) : (t.restrict _ (hcl S hs) (hsub S hs)).gen ∈ H := by
    induction S using Finset.induction_on with
    | empty => simp [gen_empty]
    | @insert A S hA ih =>
      have hAF := hs (Finset.mem_insert_self A S)
      have hSF := (Finset.subset_insert A S).trans hs
      have hAt : A ⊆ t.base := fun x hx => cover ▸ mem_iUnion₂.mpr ⟨A, hAF, hx⟩
      have hd : Disjoint A (⋃ V ∈ S, V) := disjoint_iUnion₂_right.mpr fun V hV =>
        sep A hAF V (hSF hV) (fun he => hA (he ▸ hV))
      have he := t.gen_union (hc A hAF) (hcl S hSF) hAt (hsub S hSF) hd
      have hm := H.mul_mem (mem A hAF hAt) (ih hSF)
      rw [← he] at hm
      simpa only [Finset.set_biUnion_insert] using hm
  have hm := piece F (by rfl)
  simp only [cover] at hm
  exact hm

end MathlibExt.GroupTheory.JuschenkoMonod
