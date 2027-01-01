/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Certificate
import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Crossings
import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Perturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Drawings from ordered extensions

The sign conditions on triangles and edge heights are open. Perturb in a space that
also includes the isolated vertices. Three-point general position excludes all contacts
at vertices, and the horizontal ray bound excludes crossings in edge interiors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph SimpleGraph.UpwardFaces Cslib.Algorithms.Lean.Geometry Filter Topology

variable {k : ℕ} {F : Fin k → Fin k → Fin k → Prop} {o p r : Fin k}

private theorem frame (H : Ordered F o p r) : ∃ g, Frame o p r g := by
  have a := H.ne H.outer
  have b := H.ne (H.rot H.outer)
  have c := H.ne (H.rot (H.rot H.outer))
  let g (x : Fin k) : ℝ × ℝ := (if x = o then if p < r then 1 else -1 else 0, x.val)
  refine ⟨g, ?_, fun _ _ _ _ h => Nat.cast_lt.mpr h⟩
  rcases b.lt_or_gt with h | h
  · have e : (p.val : ℝ) < r.val := Nat.cast_lt.mpr h
    simp only [turn_eq, g, a.symm, c, h, ite_true, ite_false]
    linarith
  · have e : (r.val : ℝ) < p.val := Nat.cast_lt.mpr h
    simp only [turn_eq, g, a.symm, c, h.not_gt, ite_true, ite_false]
    linarith

private theorem general {W : Type*} [Finite W] (H : Ordered F o p r)
    {label : Fin k → W} (inj : Function.Injective label) :
    ∃ f : W → ℝ × ℝ, Realizes F o p r (f ∘ label) (f ∘ label) ∧ Function.Injective f ∧
      ∀ a b c, a ≠ b → b ≠ c → c ≠ a → planarTurn (f a) (f b) (f c) ≠ 0 := by
  obtain ⟨g, hg⟩ := frame H
  obtain ⟨f, D⟩ := H.straighten hg
  let u := Function.extend label f (fun _ => (0, 0))
  have fixed (i : Fin k) : u (label i) = f i := inj.extend_apply _ _ _
  have up : ∀ᶠ w in 𝓝 u, ∀ i j, Edge F i j → i < j →
      (w (label i)).2 < (w (label j)).2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : Edge F i j ∧ i < j
    · have a : (u (label i)).2 < (u (label j)).2 := by rw [fixed, fixed]; exact D.up h.1 h.2
      exact (((continuous_apply (label i)).snd.continuousAt).eventually_lt
        (continuous_apply (label j)).snd.continuousAt a).mono fun _ b _ _ => b
    · exact Eventually.of_forall fun _ e l => (h ⟨e, l⟩).elim
  have pos : ∀ᶠ w in 𝓝 u, ∀ i j l, F i j l → ¬ Cyc o p r i j l →
      0 < planarTurn (w (label i)) (w (label j)) (w (label l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases h : F i j l ∧ ¬ Cyc o p r i j l
    · have c : Continuous (fun w : W → ℝ × ℝ => planarTurn (w (label i)) (w (label j))
          (w (label l))) := by simp only [turn_eq]; fun_prop
      have e : 0 < planarTurn (u (label i)) (u (label j)) (u (label l)) := by
        rw [fixed, fixed, fixed]
        exact D.pos h.1 h.2
      exact (c.continuousAt.eventually (lt_mem_nhds e)).mono fun _ b _ _ => b
    · exact Eventually.of_forall fun _ e n => (h ⟨e, n⟩).elim
  obtain ⟨w, ⟨hw, hp⟩, hi, ht⟩ := perturb (up.and pos)
  exact ⟨w, ⟨fun _ _ => rfl, fun x y => hw x y, fun x y z => hp x y z⟩,
    fun _ _ e => hi (congrArg Prod.snd e), ht⟩

private theorem segment_properties {A B Z : ℝ × ℝ} (h : Z ∈ Segment A B) (lt : A.2 < B.2) :
    planarTurn A B Z = 0 ∧ (Z = A ∨ Z = B ∨ (A.2 < Z.2 ∧ Z.2 < B.2)) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  constructor
  · rw [turn_eq, hx, hy]; ring
  rcases ht.eq_or_lt with e | a
  · left; ext <;> simp [hx, hy, ← e]
  rcases ht'.eq_or_lt with e | b
  · right; left; ext <;> simp [hx, hy, e]
  · right; right
    constructor <;> nlinarith

/-- If the arcs of a digraph on a finite vertex set are represented by increasing edges
of an ordered spherical triangular map under injective labelings into a common finite set,
then the digraph has a straight-line upward drawing. -/
theorem drawing_of_ordered {W V : Type*} [Finite W] (G : Digraph V)
    (H : Ordered F o p r) {label : Fin k → W} {index : V → W}
    (inj : Function.Injective label) (idx : Function.Injective index)
    (arcs : ∀ ⦃a b⦄, G.Adj a b → ∃ x y, label x = index a ∧ label y = index b ∧
      x < y ∧ Edge F x y) : ∃ f, IsUpwardPlanarDrawing G f := by
  obtain ⟨f, D, hf, ht⟩ := general H inj
  let u := f ∘ index
  have up {a b : V} (e : G.Adj a b) : (u a).2 < (u b).2 := by
    obtain ⟨x, y, hx, hy, lt, g⟩ := arcs e
    simpa only [u, Function.comp_apply, hx, hy] using D.up g lt
  have alone {a b : V} (w : V) (e : G.Adj a b) (h : u w ∈ Segment (u a) (u b)) :
      w = a ∨ w = b := by
    by_contra! n
    have ne : a ≠ b := by rintro rfl; exact (up e).false
    exact ht _ _ _ (idx.ne ne) (idx.ne n.2.symm) (idx.ne n.1) (segment_properties h (up e)).1
  refine ⟨u, hf.comp idx, fun _ _ => up, ?_, fun _ _ => alone⟩
  intro a b c d e g ne Z h
  obtain ⟨m, h₁⟩ := segment_properties h.1 (up e)
  obtain ⟨n, h₂⟩ := segment_properties h.2 (up g)
  have atEnd (w : V) (he : Z = u w) :
      Z ∈ ({u a, u b} : Set (ℝ × ℝ)) ∩ {u c, u d} := by
    subst Z
    have := alone w e h.1
    have := alone w g h.2
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rcases h₁ with rfl | rfl | ⟨h₁, h₁'⟩
  · exact atEnd a rfl
  · exact atEnd b rfl
  rcases h₂ with rfl | rfl | ⟨h₂, h₂'⟩
  · exact atEnd c rfl
  · exact atEnd d rfl
  obtain ⟨i, j, hi, hj, _, ei⟩ := arcs e
  obtain ⟨x, y, hx, hy, _, ex⟩ := arcs g
  have ha : (f ∘ label) i = u a := congrArg f hi
  have hb : (f ∘ label) j = u b := congrArg f hj
  have hc : (f ∘ label) x = u c := congrArg f hx
  have hd : (f ∘ label) y = u d := congrArg f hy
  have ij := D.unique_hit (Z := Z) H ei ex (by rwa [ha]) (by rwa [hb])
    (by rwa [hc]) (by rwa [hd]) (by rwa [ha, hb]) (by rwa [hc, hd])
  obtain ⟨rfl, rfl⟩ := ij
  exact (ne (by rw [idx (hi.symm.trans hx), idx (hj.symm.trans hy)])).elim

/-- Each ordered extension gives a straight-line upward drawing of the input. -/
theorem feasible_of_extension (i : UpwardPlanarityTestingInstance)
    (e : Extension i) : UpwardPlanarityTestingFeasible i := by
  obtain ⟨k, _, F, o, p, r, label, H, _, hinj, bound, arcs⟩ := e
  let l (x : Fin k) : Fin (i.1 + 3) := ⟨label x, bound x⟩
  let u (x : Fin i.1) : Fin (i.1 + 3) := ⟨x.val, by omega⟩
  refine drawing_of_ordered (Graph i) H (label := l) (index := u)
    (fun _ _ h => hinj (congrArg Fin.val h))
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (i.1 + 3)) h)) ?_
  intro a b h
  obtain ⟨x, y, hx, hy, lt, xy⟩ := arcs (a.val, b.val) h
  exact ⟨x, y, Fin.ext hx, Fin.ext hy, lt, xy⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
