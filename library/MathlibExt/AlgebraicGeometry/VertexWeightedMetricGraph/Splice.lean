/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel

/-!
# Replacement of two consecutive intervals by one

An interval map is used only on its closed parameter interval. Concatenating two maps
with a common endpoint neither loses nor introduces path lengths, even when arbitrary
other steps in the graph remain available.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Oriented interval map.** An interval map has positive length and a parametrization
whose values are used only on the closed interval from zero to that length. -/
public structure Arc (X : Type) where
  /-- The length of the coordinate interval. -/
  len : ℝ
  /-- Each interval has positive length. -/
  pos : 0 < len
  /-- The parametrization, evaluated only at coordinates in the interval. -/
  pt : ℝ → X

namespace Arc
variable {X : Type} (A B : Arc X)

/-- **Interval step.** A step traverses two in-range coordinates of a single interval
with length equal to their absolute difference. -/
@[expose] public def Step (x y : X) (r : ℝ) := ∃ s ∈ Set.Icc 0 A.len, ∃ t ∈ Set.Icc 0 A.len,
  x = A.pt s ∧ y = A.pt t ∧ r = |s - t|

/-- **Concatenated interval.** Follow the first parametrization, then the second with the
origin shifted to the length of the first. -/
@[expose] public noncomputable def splice : Arc X where
  len := A.len + B.len
  pos := add_pos A.pos B.pos
  pt t := if t ≤ A.len then A.pt t else B.pt (t - A.len)

/-- **Left portion of a concatenation.** Up to the breakpoint the joined map has its
original left coordinate. -/
public theorem splice_left {t : ℝ} (h : t ≤ A.len) : (A.splice B).pt t = A.pt t :=
  ite_eq_left h

/-- **Right portion of a concatenation.** After the breakpoint the joined map has its
translated right coordinate, including the breakpoint when the two ends agree. -/
public theorem splice_right (hj : A.pt A.len = B.pt 0) {t : ℝ} (h : A.len ≤ t) :
    (A.splice B).pt t = B.pt (t - A.len) := by
  rcases h.eq_or_lt with rfl | h
  · simpa [splice] using hj
  · exact ite_eq_right h.not_ge

private theorem step_sym {x y r} (h : A.Step x y r) : A.Step y x r := by
  obtain ⟨s,hs,t,ht,rfl,rfl,rfl⟩ := h
  exact ⟨t,ht,s,hs,rfl,rfl,abs_sub_comm ..⟩

private theorem forward (hj : A.pt A.len = B.pt 0) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (A.len + B.len)) (ht : t ∈ Set.Icc 0 (A.len + B.len)) (hst : s ≤ t) :
    Travel (fun x y l => A.Step x y l ∨ B.Step x y l) ((A.splice B).pt s)
      ((A.splice B).pt t) |s - t| := by
  by_cases htL : t ≤ A.len
  · exact Travel.single (.inl ⟨s, ⟨hs.1, hst.trans htL⟩, t, ⟨ht.1, htL⟩,
      A.splice_left B (hst.trans htL), A.splice_left B htL, rfl⟩)
  have hlim (u : ℝ) (hu : A.len ≤ u) (hu' : u ≤ A.len + B.len) :
      u - A.len ∈ Set.Icc 0 B.len := ⟨sub_nonneg.mpr hu, by linarith⟩
  have ht' := hlim t (le_of_not_ge htL) ht.2
  by_cases hsL : s ≤ A.len
  · have h₁ : A.Step ((A.splice B).pt s) (A.pt A.len) |s - A.len| :=
      ⟨s, ⟨hs.1, hsL⟩, A.len, ⟨A.pos.le, le_rfl⟩, A.splice_left B hsL, rfl, rfl⟩
    have h₂ : B.Step (A.pt A.len) ((A.splice B).pt t) |0 - (t - A.len)| :=
      ⟨0, ⟨le_rfl, B.pos.le⟩, t - A.len, ht', hj, A.splice_right B hj (le_of_not_ge htL), rfl⟩
    have he : |s - A.len| + |0 - (t - A.len)| = |s - t| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hsL), abs_of_nonpos (sub_nonpos.mpr ht'.1),
        abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    exact he ▸ Travel.cons (Or.inl h₁) (Travel.single (Or.inr h₂))
  · exact Travel.single (.inr ⟨s - A.len, hlim s (le_of_not_ge hsL) hs.2, t - A.len, ht',
      A.splice_right B hj (le_of_not_ge hsL), A.splice_right B hj (le_of_not_ge htL),
      by rw [sub_sub_sub_cancel_right]⟩)

private theorem splitStep (hj : A.pt A.len = B.pt 0) {x y r} (h : (A.splice B).Step x y r) :
    Travel (fun x y l => A.Step x y l ∨ B.Step x y l) x y r := by
  obtain ⟨s, hs, t, ht, rfl, rfl, rfl⟩ := h
  rcases le_total s t with h | h
  · exact forward A B hj hs ht h
  · rw [abs_sub_comm]
    exact (forward A B hj ht hs h).reverse fun q => q.imp (step_sym A) (step_sym B)

private theorem joinedStep (hj : A.pt A.len = B.pt 0) {x y r} (h : A.Step x y r ∨ B.Step x y r) :
    (A.splice B).Step x y r := by
  rcases h with ⟨s,hs,t,ht,rfl,rfl,rfl⟩ | ⟨s,hs,t,ht,rfl,rfl,rfl⟩
  · have H (u : ℝ) (hu : u ∈ Set.Icc 0 A.len) : u ∈ Set.Icc 0 (A.splice B).len :=
      ⟨hu.1, hu.2.trans (le_add_of_nonneg_right B.pos.le)⟩
    exact ⟨s,H s hs,t,H t ht,(A.splice_left B hs.2).symm,(A.splice_left B ht.2).symm,rfl⟩
  · have H (u : ℝ) (hu : u ∈ Set.Icc 0 B.len) : A.len + u ∈ Set.Icc 0 (A.splice B).len :=
      ⟨add_nonneg A.pos.le hu.1, add_le_add le_rfl hu.2⟩
    have he (u : ℝ) (hu : 0 ≤ u) : (A.splice B).pt (A.len + u) = B.pt u := by
      rw [A.splice_right B hj (le_add_of_nonneg_right hu), add_sub_cancel_left]
    exact ⟨_, H s hs, _, H t ht, (he s hs.1).symm, (he t ht.1).symm,
      by rw [add_sub_add_left_eq_sub]⟩

/-- **Substituting paths.** Replacing each segment by a path of the same length preserves
total length and both endpoints. -/
public theorem _root_.WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel.substitute
    {P Q : X → X → ℝ → Prop} (hs : ∀ {x y r}, P x y r → Travel Q x y r) {x y r}
    (h : Travel P x y r) : Travel Q x y r := by
  induction h with
  | nil => exact .nil _
  | cons hp _ ih => exact (hs hp).append ih

/-- **Exact preservation of path lengths under an interval split.** In the presence of
any other unchanged steps, a path in the joined interval system has the same endpoints
and length as a path in the split system, and conversely. -/
public theorem travel_splice {A B : Arc X} (hj : A.pt A.len = B.pt 0)
    {P : X → X → ℝ → Prop} {x y l} :
    Travel (fun u v r => P u v r ∨ (A.splice B).Step u v r) x y l ↔
    Travel (fun u v r => P u v r ∨ A.Step u v r ∨ B.Step u v r) x y l := by
  constructor <;> apply Travel.substitute
  · rintro _ _ _ (h | h)
    · exact Travel.single (.inl h)
    · exact (splitStep A B hj h).substitute (fun h => Travel.single (.inr h))
  · rintro _ _ _ (h | h)
    · exact Travel.single (.inl h)
    · exact Travel.single (.inr (joinedStep A B hj h))

end Arc
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
