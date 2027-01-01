/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Pullback

/-!
# Avoiding a sequence of marked windows

Suppose a finite list of windows is ordered so each earlier window ends no later than any
later window begins. In every window, assume every left prefix extends to a right prefix whose
entire atom avoids the forbidden set. There is a continuous prefix-preserving map that fixes
coordinates outside the windows. At each window, the right-prefix atom of every image point
avoids that window's forbidden set.

## References

* [M. Talagrand, *Maharam's problem* (§5, Corollary 5.4 and (5.10))][talagrand2006maharam]
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.Talagrand

/-- Extend a finite prefix using the first value in every remaining coordinate. -/
def extendPrefix {n : ℕ} (p : Prefix n) : Point := fun i ↦
  if h : i ≤ n then p ⟨i, Nat.lt_succ_of_le h⟩ else ⟨0, by positivity⟩

/-- Filling the tail does not change any coordinate of the prefix. -/
theorem agree_extendPrefix (m : ℕ) (x : Point) : Agree m (extendPrefix (restrictPrefix m x)) x := by
  intro i hi
  simp [extendPrefix, hi, restrictPrefix]

/-- A prefix-preserving map of this product is continuous. -/
theorem PreservesPrefixes.continuous {f : Point → Point} (hf : PreservesPrefixes f) :
    Continuous f := by
  refine continuous_pi fun i ↦ ?_
  let φ (p : Prefix i) := f (extendPrefix p) i
  have he : (fun x ↦ f x i) = φ ∘ restrictPrefix i := funext fun x ↦
    (hf i _ x (agree_extendPrefix _ _) i le_rfl).symm
  rw [he]
  exact (continuous_of_discreteTopology (f := φ)).comp
    (continuous_pi fun j ↦ continuous_apply j.val)

/-- A window carries the event whose points this step is to avoid. -/
structure Window where
  /-- Last coordinate of the preserved prefix. -/
  left : ℕ
  /-- Last coordinate of the chosen extension. -/
  right : ℕ
  /-- Region that the extension must avoid. -/
  forbidden : Set Point

/-- Every left prefix has an extension whose entire right atom avoids the forbidden set. -/
def Window.hasHole (w : Window) : Prop := ∀ x : Point, ∃ z : Point, Agree w.left z x ∧
  ∀ y : Point, Agree w.right y z → y ∉ w.forbidden

/-- Modify only coordinates in one window. The same right atom works for every continuation
of the point's prefix. -/
theorem Window.avoid (w : Window) (h : w.hasHole) : ∃ f : Point → Point, PreservesPrefixes f ∧
    (∀ x i, i ≤ w.left ∨ w.right < i → f x i = x i) ∧
    ∀ x y, Agree w.right y (f x) → y ∉ w.forbidden := by
  classical
  choose z hleft hsafe using fun p : Prefix w.left ↦ h (extendPrefix p)
  let f (x : Point) (i : ℕ) :=
    if w.left < i ∧ i ≤ w.right then z (restrictPrefix w.left x) i else x i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n x y hxy i hi
    by_cases hwin : w.left < i ∧ i ≤ w.right
    · have he : restrictPrefix w.left x = restrictPrefix w.left y :=
        prefix_eq_iff.mpr (fun j hj ↦ hxy j (hj.trans (hwin.1.le.trans hi)))
      simp [f, hwin, he]
    · simpa [f, hwin] using hxy i hi
  · intro x i hout
    simp [f, show ¬ (w.left < i ∧ i ≤ w.right) by omega]
  · intro x y hy
    apply hsafe (restrictPrefix w.left x) y
    intro i hi
    rw [hy i hi]
    by_cases hl : i ≤ w.left
    · simp only [f, Nat.not_lt.mpr hl, false_and, ite_false]
      exact ((hleft _ i hl).trans (agree_extendPrefix w.left x i hl)).symm
    · simp [f, Nat.lt_of_not_ge hl, hi]

/-- One continuous prefix-preserving map avoids all the forbidden events for a sequence of
ordered windows and changes no coordinate outside them. -/
theorem avoid_windows (ws : List Window) (hord : ws.Pairwise (fun a b ↦ a.right ≤ b.left))
    (hhole : ∀ w ∈ ws, w.hasHole) : ∃ f : Point → Point, PreservesPrefixes f ∧ Continuous f ∧
    (∀ x i, (∀ w ∈ ws, i ≤ w.left ∨ w.right < i) → f x i = x i) ∧
    ∀ w ∈ ws, ∀ x y, Agree w.right y (f x) → y ∉ w.forbidden := by
  induction ws with
  | nil => exact ⟨id, fun _ _ _ h ↦ h, continuous_id, fun _ _ _ ↦ rfl, by simp⟩
  | cons w ws ih =>
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hord
    obtain ⟨g, hg, hfixed, hsafe⟩ := w.avoid (hhole w List.mem_cons_self)
    obtain ⟨f, hf, _, hfixed', hsafe'⟩ := ih hrest fun v hv ↦ hhole v (List.mem_cons_of_mem _ hv)
    have hp : PreservesPrefixes (f ∘ g) := fun n x y h ↦ hf n _ _ (hg n x y h)
    refine ⟨f ∘ g, hp, hp.continuous, ?_, ?_⟩
    · intro x i hi
      exact (hfixed' (g x) i (fun v hv ↦ hi v (List.mem_cons_of_mem _ hv))).trans
        (hfixed x i (hi w List.mem_cons_self))
    · intro v hv x y hxy
      rcases List.mem_cons.mp hv with rfl | hv
      · apply hsafe x y
        exact fun i hi ↦ (hxy i hi).trans (hfixed' (g x) i
          (fun w' hw' ↦ Or.inl (hi.trans (hhead w' hw'))))
      · exact hsafe' v hv (g x) y hxy

end MathlibExt.MeasureTheory.Talagrand
