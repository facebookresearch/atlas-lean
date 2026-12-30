/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Networks
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# Compressing an integer lattice tree

Minimize the cost on one coordinate axis, breaking ties by the sum of all labels.
Moving a nonterminal level in either direction by one preserves the average cost.
Thus a least sum of labels forces every level to be a terminal coordinate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open Finset SimpleGraph

local notation "Pt" => (ℤ × ℤ)

private def moveLevel (z d t : ℤ) : ℤ := if t = z then t + d else t

private theorem midpoint_cost (a b z : ℤ) :
    |moveLevel z 1 a - moveLevel z 1 b| + |moveLevel z (-1) a - moveLevel z (-1) b| =
      |a - b| + |a - b| := by
  unfold moveLevel
  by_cases ha : a = z <;> by_cases hb : b = z <;>
    simp only [ha, hb, ite_true, ite_false, abs_eq_max_neg] <;> omega

private theorem adjust_axis {V E : Type} [Finite V] (edges : Finset E) (a b : E → V)
    (f : V → ℤ) (P : Finset ℤ) (ne : P.Nonempty) :
    ∃ g : V → ℤ, (∀ v, g v ∈ P) ∧ (∀ v, f v ∈ P → g v = f v) ∧
      (∑ i ∈ edges, |g (a i) - g (b i)|) ≤ ∑ i ∈ edges, |f (a i) - f (b i)| := by
  classical
  let := Fintype.ofFinite V
  let l := P.min' ne
  let h := P.max' ne
  have lh : l ≤ h := min'_le _ _ (max'_mem P ne)
  let F := (Icc (fun _ : V ↦ l) (fun _ ↦ h)).filter fun g ↦ ∀ v, f v ∈ P → g v = f v
  let init := fun v ↦ max l (min h (f v))
  have hi : init ∈ F := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨fun v ↦ le_max_left _ _,
      fun v ↦ max_le lh (min_le_left _ _)⟩, ?_⟩
    intro v hv
    exact (show max l (min h (f v)) = f v by
      rw [min_eq_right (le_max' _ _ hv), max_eq_right (min'_le _ _ hv)])
  let cost := fun g : V → ℤ ↦ ∑ i ∈ edges, |g (a i) - g (b i)|
  have hc : cost init ≤ cost f := by
    apply sum_le_sum
    intro i _
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  obtain ⟨g, hg, hbest⟩ := F.exists_min_image cost ⟨_, hi⟩
  let opt := F.filter fun v ↦ cost v = cost g
  obtain ⟨u, hu, hs⟩ :=
    opt.exists_min_image (fun v ↦ ∑ x, v x) ⟨g, mem_filter.mpr ⟨hg, rfl⟩⟩
  obtain ⟨huf, hcost⟩ := mem_filter.mp hu
  obtain ⟨hbox, hfix⟩ := mem_filter.mp huf
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hbox
  refine ⟨u, ?_, hfix, hcost.le.trans ((hbest _ hi).trans hc)⟩
  intro v
  by_contra hv
  have hl : l < u v := lt_of_le_of_ne (hlo v) (fun e ↦ hv (e ▸ min'_mem P ne))
  have hh : u v < h := lt_of_le_of_ne (hhi v) (fun e ↦ hv (e.symm ▸ max'_mem P ne))
  let w := fun (d : ℤ) (x : V) ↦ moveLevel (u v) d (u x)
  have good (d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1) : w d ∈ F := by
    have hx (x : V) : l ≤ w d x ∧ w d x ≤ h := by
      have hx : l ≤ u x := hlo x
      have hy : u x ≤ h := hhi x
      simp only [w, moveLevel]
      split <;> omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨fun x ↦ (hx x).1, fun x ↦ (hx x).2⟩, ?_⟩
    intro x hP
    have he : f x ≠ u v := fun e ↦ hv (e ▸ hP)
    simp [w, moveLevel, hfix x hP, he]
  have he : cost (w 1) + cost (w (-1)) = cost u + cost u := by
    unfold cost
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ ↦ midpoint_cost _ _ _)
  have hp := hbest _ (good 1 (by decide) (by decide))
  have hm := good (-1) (by decide) (by decide)
  have hm' := hbest _ hm
  have ht : cost (w (-1)) = cost g := by omega
  have hz := hs _ (mem_filter.mpr ⟨hm, ht⟩)
  refine (not_lt_of_ge hz) (sum_lt_sum ?_ ⟨v, mem_univ v, by simp [w, moveLevel]⟩)
  intro x _
  simp only [w, moveLevel]
  split <;> omega

/-- If a nonempty finite set of integer terminals admits a tree within the given budget,
it admits one within that budget whose vertices use only the two terminal coordinate sets.
The original tree may have arbitrary extra lattice vertices. -/
public theorem compressed {i : RectilinearSteinerTreeInstance} (ne : (points i).Nonempty)
    (h : RectilinearSteinerTreeFeasible i) :
    ∃ V : Finset Pt, points i ⊆ V ∧ V ⊆ ((points i).image Prod.fst ×ˢ (points i).image Prod.snd) ∧
      ∃ T : SimpleGraph V, T.IsTree ∧ totalWeight T ≤ i.2 := by
  classical
  obtain ⟨Q, T, ht, hw⟩ := h
  let U := points i ∪ Q
  let a := fun e : Sym2 U ↦ (Quot.out e).1
  let b := fun e : Sym2 U ↦ (Quot.out e).2
  have rep (e : Sym2 U) : s(a e, b e) = e := Quot.out_eq e
  obtain ⟨x, hx, fx, cx⟩ := adjust_axis T.edgeFinset a b (fun v ↦ v.val.1)
    _ (ne.image Prod.fst)
  obtain ⟨y, hy, fy, cy⟩ := adjust_axis T.edgeFinset a b (fun v ↦ v.val.2)
    _ (ne.image Prod.snd)
  let f (v : U) := (x v, y v)
  let V := univ.image f
  let g (v : U) : V := ⟨f v, mem_image_of_mem f (mem_univ _)⟩
  have incl : points i ⊆ V := by
    intro v hv
    let u : U := ⟨v, mem_union_left _ hv⟩
    exact mem_image.mpr ⟨u, mem_univ _, Prod.ext (fx u (mem_image_of_mem _ hv))
      (fy u (mem_image_of_mem _ hv))⟩
  have : Nonempty V := nonempty_coe_sort.mpr (ne.mono incl)
  refine ⟨V, incl, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, -, rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨hx u, hy u⟩
  have sur : Function.Surjective g := by
    intro v
    obtain ⟨u, -, hu⟩ := mem_image.mp v.property
    exact ⟨u, Subtype.ext hu⟩
  have same (p : V → Prop) (hp : ∀ e ∈ T.edgeFinset, p (g (a e)) ↔ p (g (b e))) :
      ∀ u v, p u → p v := by
    intro u v
    obtain ⟨u, rfl⟩ := sur u
    obtain ⟨v, rfl⟩ := sur v
    refine propagate ht.connected (fun w ↦ p (g w)) ?_ u v
    intro r t hrt
    have eq := hp s(r, t) (mem_edgeFinset.mpr hrt)
    rcases Sym2.eq_iff.mp (rep s(r, t)) with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · rw [hr, hs] at eq
      exact eq.mp
    · rw [hr, hs] at eq
      exact eq.mpr
  obtain ⟨S, hs, bound⟩ := tree_of_links T.edgeFinset (g ∘ a) (g ∘ b) same
  refine ⟨S, hs, bound.trans (le_trans ?_ hw)⟩
  rw [totalWeight_eq_sum]
  have edge (e : Sym2 U) : edgeWeight e = rectilinear (a e) (b e) :=
    congrArg edgeWeight (rep e).symm
  simp only [Function.comp_apply, edge, g, f, rectilinear, sum_add_distrib]
  exact add_le_add cx cy

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
