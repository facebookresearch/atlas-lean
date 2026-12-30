/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Grid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving all endpoints onto the prescribed axes

For a feasible instance and finite axes containing zero and every corresponding terminal
coordinate, there is a list of weak grid steps reaching every terminal from the origin within
budget. Clip one coordinate to the grid range and move equal off-grid values together. Their
contribution to the length varies affinely between neighboring values.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

noncomputable section

private def span (E : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ :=
  (E.map fun e => f e.2 - f e.1).sum

private def move (z w x : ℝ) : ℝ := if x = z then w else x

private theorem affine (E : List (ℝ × ℝ)) (f : ℝ → ℝ) (z : ℝ) :
    ∃ a b : ℝ, ∀ w, span E (move z w ∘ f) = a * w + b := by
  induction E with
  | nil => exact ⟨0, 0, by simp [span]⟩
  | cons e E ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨(if f e.2 = z then 1 else 0) - (if f e.1 = z then 1 else 0) + a,
      (if f e.2 = z then 0 else f e.2) - (if f e.1 = z then 0 else f e.1) + b, fun w => ?_⟩
    change move z w (f e.2) - move z w (f e.1) + span E (move z w ∘ f) = _
    rw [hab]
    unfold move
    split_ifs <;> ring

private theorem collapse (E : List (ℝ × ℝ)) (G : Finset ℝ) {M : ℝ}
    (h₀ : 0 ∈ G) (hM : M ∈ G) (S : Finset ℝ) (hg : G ⊆ S)
    (hb : ∀ x ∈ S, 0 ≤ x ∧ x ≤ M) (f : ℝ → ℝ) (hf : ∀ x ∈ G, f x = x)
    (he : ∀ e ∈ E, f e.1 ∈ S ∧ f e.2 ∈ S ∧ f e.1 ≤ f e.2) :
    ∃ g : ℝ → ℝ, (∀ x ∈ G, g x = x) ∧
      (∀ e ∈ E, g e.1 ∈ G ∧ g e.2 ∈ G ∧ g e.1 ≤ g e.2) ∧ span E g ≤ span E f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h : S ⊆ G
    · exact ⟨f, hf, fun e hm => ⟨h (he e hm).1, h (he e hm).2.1, (he e hm).2.2⟩, le_rfl⟩
    obtain ⟨z, hz, hzg⟩ := Finset.not_subset.mp h
    have h₁ : 0 < z := lt_of_le_of_ne (hb z hz).1 fun h => hzg (h ▸ h₀)
    have h₂ : z < M := lt_of_le_of_ne (hb z hz).2 fun h => hzg (h.symm ▸ hM)
    obtain ⟨u, hu, hu'⟩ := (S.filter (· < z)).exists_max_image id
      ⟨0, Finset.mem_filter.mpr ⟨hg h₀, h₁⟩⟩
    obtain ⟨v, hv, hv'⟩ := (S.filter (z < ·)).exists_min_image id
      ⟨M, Finset.mem_filter.mpr ⟨hg hM, h₂⟩⟩
    obtain ⟨hus, huz⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvs, hzv⟩ := Finset.mem_filter.mp hv
    obtain ⟨a, b, hab⟩ := affine E f z
    have hcost : span E f = a * z + b := by
      have hm : move z z ∘ f = f := by
        funext x
        simp only [Function.comp_apply, move]
        split
        · exact Eq.symm (by assumption)
        · rfl
      rw [← hab z, hm]
    obtain ⟨w, hw, huw, hwv, hwc⟩ : ∃ w ∈ S.erase z, u ≤ w ∧ w ≤ v ∧
        span E (move z w ∘ f) ≤ span E f := by
      rcases le_total 0 a with ha | ha
      · exact ⟨u, Finset.mem_erase.mpr ⟨huz.ne, hus⟩, le_rfl, (huz.trans hzv).le,
          by rw [hab, hcost]; gcongr⟩
      · exact ⟨v, Finset.mem_erase.mpr ⟨hzv.ne', hvs⟩, (huz.trans hzv).le, le_rfl,
          by rw [hab, hcost]; exact add_le_add_left (mul_le_mul_of_nonpos_left hzv.le ha) b⟩
    have hm (x) (hx : x ∈ S) : move z w x ∈ S.erase z := by
      unfold move
      split
      · exact hw
      · exact Finset.mem_erase.mpr ⟨by assumption, hx⟩
    have hmono (x y) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : move z w x ≤ move z w y := by
      unfold move
      split_ifs with h1 h2 h3
      · exact le_rfl
      · subst x
        exact hwv.trans (hv' y (Finset.mem_filter.mpr ⟨hy, lt_of_le_of_ne hxy (Ne.symm h2)⟩))
      · subst y
        exact le_trans (hu' x (Finset.mem_filter.mpr ⟨hx, lt_of_le_of_ne hxy h1⟩)) huw
      · exact hxy
    have hfix (x) (hx : x ∈ G) : (move z w ∘ f) x = x := by
      have hne : x ≠ z := by rintro rfl; exact hzg hx
      simp only [Function.comp_apply, hf x hx, move, ite_eq_right hne]
    obtain ⟨g, hgf, hge, hgc⟩ := ih _ (Finset.erase_ssubset hz)
      (Finset.subset_erase.mpr ⟨hg, hzg⟩) (fun x hx => hb _ (Finset.mem_erase.mp hx).2)
      (move z w ∘ f) hfix fun e hE => by
        obtain ⟨hx, hy, hxy⟩ := he e hE
        exact ⟨hm _ hx, hm _ hy, hmono _ _ hx hy hxy⟩
    exact ⟨g, hgf, hge, hgc.trans hwc⟩

private theorem axis (E : List (ℝ × ℝ)) (h : ∀ e ∈ E, e.1 ≤ e.2)
    (X : Finset ℕ) (hx : 0 ∈ X) :
    ∃ f : ℝ → ℕ, (∀ n ∈ X, f n = n) ∧
      (∀ e ∈ E, f e.1 ∈ X ∧ f e.2 ∈ X ∧ f e.1 ≤ f e.2) ∧
      span E (fun t => (f t : ℝ)) ≤ span E id := by
  let G := X.image (Nat.cast : ℕ → ℝ)
  have h₀ : (0 : ℝ) ∈ G := Finset.mem_image.mpr ⟨0, hx, Nat.cast_zero⟩
  let M := G.max' ⟨0, h₀⟩
  have hM : M ∈ G := G.max'_mem _
  have hm : 0 ≤ M := G.le_max' _ h₀
  let clip (t : ℝ) := min (max t 0) M
  have hi (t) : 0 ≤ clip t ∧ clip t ≤ M :=
    ⟨le_min (le_max_right _ _) hm, min_le_right _ _⟩
  have hb (t) (ht : t ∈ G) : 0 ≤ t ∧ t ≤ M := by
    refine ⟨?_, G.le_max' _ ht⟩
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    exact Nat.cast_nonneg _
  have hc (t) (ht : t ∈ G) : clip t = t := by
    exact (congrArg (min · M) (max_eq_left (hb t ht).1)).trans (min_eq_left (hb t ht).2)
  let S := G ∪ (E.map fun e => clip e.1).toFinset ∪ (E.map fun e => clip e.2).toFinset
  have hs (t) (ht : t ∈ S) : 0 ≤ t ∧ t ≤ M := by
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map] at ht
    rcases ht with (h' | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact hb t h'
    · exact hi _
    · exact hi _
  have hl (e) (he : e ∈ E) : clip e.1 ∈ S ∧ clip e.2 ∈ S ∧ clip e.1 ≤ clip e.2 := by
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact ⟨.inl (.inr ⟨e, he, rfl⟩), .inr ⟨e, he, rfl⟩,
      min_le_min (max_le_max (h e he) le_rfl) le_rfl⟩
  have hclip : span E clip ≤ span E id := by
    apply List.sum_le_sum
    intro e he
    apply le_trans (le_abs_self _)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_max_sub_max_le_abs _ _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr (h e he)))
    · rw [sub_self, abs_zero]
      exact sub_nonneg.mpr (h e he)
  obtain ⟨g, hfix, hgood, hcost⟩ := collapse E G h₀ hM S
    (fun _ ht => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl ht)))) hs clip hc hl
  have hround (t) (ht : t ∈ G) : ⌊t⌋₊ ∈ X ∧ (⌊t⌋₊ : ℝ) = t := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    rw [Nat.floor_natCast]
    exact ⟨hn, rfl⟩
  refine ⟨fun t => ⌊g t⌋₊, ?_, ?_, ?_⟩
  · intro n hn
    exact (congrArg Nat.floor (hfix _ (Finset.mem_image_of_mem (Nat.cast : ℕ → ℝ) hn))).trans
      (Nat.floor_natCast n)
  · intro e he
    obtain ⟨h₁, h₂, h₃⟩ := hgood e he
    exact ⟨(hround _ h₁).1, (hround _ h₂).1, Nat.floor_mono h₃⟩
  · refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left ?_))) (hcost.trans hclip)
    intro e he
    exact congrArg₂ (· - ·) (hround _ (hgood e he).2.1).2 (hround _ (hgood e he).1).2

end

/-- Both endpoints lie on the given grid, neither coordinate decreases, and at least one
coordinate stays fixed. The step may have zero length. -/
@[expose] public def WeakStep (X Y : Finset ℕ) (e : GridEdge) : Prop :=
  (e.1.1 ∈ X ∧ e.1.2 ∈ Y) ∧ (e.2.1 ∈ X ∧ e.2.2 ∈ Y) ∧
  e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2 ∧ (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2)

/-- For a feasible instance, if both axes contain zero and all respective terminal coordinates,
there exists a list of weak steps on that grid whose total length is within budget and along
which every terminal is reachable from the origin. -/
public theorem snap {i : RectilinearSteinerArborescenceInstance} {X Y : Finset ℕ}
    (hx : 0 ∈ X) (hy : 0 ∈ Y) (ht : ∀ p ∈ i.1, p.1 ∈ X ∧ p.2 ∈ Y)
    (h : RectilinearSteinerArborescenceFeasible i) :
    ∃ E : List GridEdge, (∀ e ∈ E, WeakStep X Y e) ∧ (E.map distStep).sum ≤ i.2 ∧
      ∀ p ∈ i.1, Relation.ReflTransGen (fun a b => (a, b) ∈ E) (0, 0) p := by
  obtain ⟨T, ⟨hd, _, _, ⟨A, ha⟩, hp⟩, hk⟩ := h
  let xs := T.map fun e => (e.1.1, e.2.1)
  let ys := T.map fun e => (e.1.2, e.2.2)
  have ax : ∀ e ∈ xs, e.1 ≤ e.2 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact (hd _ he).elim (fun h => h.2.le) (fun h => h.1.le)
  have ay : ∀ e ∈ ys, e.1 ≤ e.2 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact (hd _ he).elim (fun h => h.1.le) (fun h => h.2.le)
  obtain ⟨f, hfix, hfx, hcx⟩ := axis xs ax X hx
  obtain ⟨g, hgix, hgy, hcy⟩ := axis ys ay Y hy
  let point (a : ℝ × ℝ) := (f a.1, g a.2)
  let image (e : (ℝ × ℝ) × (ℝ × ℝ)) : GridEdge := (point e.1, point e.2)
  have weak (e) (he : e ∈ T) : WeakStep X Y (image e) := by
    obtain ⟨h₁, h₂, hf⟩ := hfx _ (List.mem_map_of_mem he)
    obtain ⟨h₃, h₄, hg⟩ := hgy _ (List.mem_map_of_mem he)
    exact ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩, hf, hg,
      (hd _ he).symm.imp (fun h => congrArg f h.1) (fun h => congrArg g h.1)⟩
  refine ⟨T.map image, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact weak e he
  · have hc : span xs id + span ys id = (T.map edgeLength).sum := by
      simp only [span, xs, ys, List.map_map, Function.comp_def, id_eq]
      rw [← List.sum_map_add]
      rfl
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans (le_of_eq ?_) ((add_le_add hcx hcy).trans (hc.le.trans hk))
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def, span, xs, ys]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have hw := weak e he
    rw [distStep, Nat.cast_add, Nat.cast_sub hw.2.2.1, Nat.cast_sub hw.2.2.2.1]
  · intro p hpt
    let _ := edgeQuiver T
    have allPaths (b : vertices T) (q : Quiver.Path (origin T) b) :
        Relation.ReflTransGen (fun a b => (a, b) ∈ T.map image)
          (point (origin T).val) (point b.val) := by
      induction q with
      | nil => exact .refl
      | cons q e ih => exact ih.tail (List.mem_map_of_mem (f := image) e.down)
    let v : vertices T := ⟨((p.1 : ℝ), (p.2 : ℝ)), hp _ hpt⟩
    have q : Quiver.Path (origin T) v := ha ▸ (@Quiver.Arborescence.uniquePath _ _ A v).default
    have hz : point (origin T).val = (0, 0) := by
      simpa only [point, origin, Nat.cast_zero] using
        (Prod.ext (hfix 0 hx) (hgix 0 hy) : (f (↑(0 : ℕ)), g (↑(0 : ℕ))) = (0, 0))
    have hv : point v.val = p := Prod.ext (hfix _ (ht p hpt).1) (hgix _ (ht p hpt).2)
    exact hz ▸ hv ▸ allPaths v q

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
