/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Exit from a finite interval

For continuous paths, exiting an open interval is hitting a closed set. Whether a
path is still inside through time `s` is a measurable event in the filtration at `s`:
restrict the path to the compact interval ending at `s` and test if its image is
contained in the open spatial interval. No right continuity of the filtration is needed.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {a T l r s : ℝ} {Y : ℝ → ℝ}

/-- The infimum of the times on `[a,T]` outside `(l,r)`, using `T` for no exit. -/
def exitAt (Y : ℝ → ℝ) (a T l r : ℝ) :=
  hittingBtwn (fun t (_ : Unit) => Y t) (Ioo l r)ᶜ a T ()

/-- `hittingBtwn_mem_Icc` puts the capped exit in `[a,T]` for `a ≤ T`. -/
theorem exitAt_mem (hT : a ≤ T) (Y : ℝ → ℝ) (l r : ℝ) : exitAt Y a T l r ∈ Icc a T :=
  hittingBtwn_mem_Icc hT ()

/-- By `hittingBtwn_le_of_mem`, a time in `[a,T]` with the path outside `(l,r)`
bounds the exit from above. -/
theorem exitAt_le (hs : s ∈ Icc a T) (hy : Y s ∉ Ioo l r) : exitAt Y a T l r ≤ s :=
  hittingBtwn_le_of_mem hs.1 hs.2 hy

/-- By `notMem_of_lt_hittingBtwn`, from `a` until strictly before exit the path is
in the open interval. -/
theorem before_exit (hs : s ∈ Ico a (exitAt Y a T l r)) : Y s ∈ Ioo l r := by
  exact not_not.mp (notMem_of_lt_hittingBtwn hs.2 hs.1)

/-- For a continuous path an exit strictly before the cap is outside the open interval. -/
theorem exitAt_outside (hc : Continuous Y) (h : exitAt Y a T l r < T) :
    Y (exitAt Y a T l r) ∉ Ioo l r := by
  classical
  have he : ∃ t ∈ Icc a T, Y t ∈ (Ioo l r)ᶜ := by
    obtain ⟨t, ht, hy⟩ := (hittingBtwn_lt_iff T le_rfl).mp h
    exact ⟨t, ⟨ht.1, ht.2.le⟩, hy⟩
  have hK : IsCompact (Icc a T ∩ {t | Y t ∈ (Ioo l r)ᶜ}) :=
    isCompact_Icc.inter_right (isOpen_Ioo.isClosed_compl.preimage hc)
  have hs := hK.sInf_mem (by obtain ⟨t, ht, hy⟩ := he; exact ⟨t, ht, hy⟩)
  unfold exitAt
  rw [hittingBtwn_def]
  simp only [he, ↓reduceIte]
  exact hs.2

/-- A continuous path is live at `s ∈ [a,T)` iff all values on `[a,s]` are inside. -/
theorem lt_exitAt_iff (hc : Continuous Y) (hs : s ∈ Ico a T) :
    s < exitAt Y a T l r ↔ ∀ t ∈ Icc a s, Y t ∈ Ioo l r := by
  refine ⟨fun h _ ht => before_exit ⟨ht.1, ht.2.trans_lt h⟩, fun h => ?_⟩
  by_contra! he
  exact exitAt_outside hc (he.trans_lt hs.2)
    (h _ ⟨(exitAt_mem (hs.1.trans hs.2.le) Y l r).1, he⟩)

/-- A continuous path initially in the open interval takes strictly positive time to
exit when `a < T`. -/
theorem exitAt_gt (hc : Continuous Y) (hT : a < T) (hy : Y a ∈ Ioo l r) :
    a < exitAt Y a T l r := by
  rw [lt_exitAt_iff hc (show a ∈ Ico a T from ⟨le_rfl, hT⟩)]
  simpa using hy

/-- For `a < T`, a continuous path starting inside stays in the closed interval
through the exit. -/
theorem through_exit (hc : Continuous Y) (hT : a < T) (hy : Y a ∈ Ioo l r)
    (hs : s ∈ Icc a (exitAt Y a T l r)) : Y s ∈ Icc l r := by
  have h : MapsTo Y (Ico a (exitAt Y a T l r)) (Ioo l r) := fun _ ht => before_exit ht
  have h' := h.closure hc
  rw [closure_Ico (exitAt_gt hc hT hy).ne, closure_Ioo (hy.1.trans hy.2).ne] at h'
  exact h' hs

/-- For `a < T`, at exit a continuous path starting inside either reaches the time cap or takes
one of the two endpoint values. -/
theorem exitAt_side (hc : Continuous Y) (hT : a < T) (hy : Y a ∈ Ioo l r) :
    exitAt Y a T l r = T ∨ Y (exitAt Y a T l r) = l ∨ Y (exitAt Y a T l r) = r := by
  have he := exitAt_mem hT.le Y l r
  rcases he.2.eq_or_lt with h|h
  · exact Or.inl h
  have ho := exitAt_outside hc h
  have hi := through_exit hc hT hy (show exitAt Y a T l r ∈ Icc a (exitAt Y a T l r) from
    ⟨he.1, le_rfl⟩)
  exact Or.inr (or_iff_not_imp_left.mpr fun hne => hi.2.eq_or_lt.resolve_right
    (fun h' => ho ⟨lt_of_le_of_ne hi.1 (Ne.symm hne), h'⟩))

/-- For a continuous path and `a ≤ T`, enlarging the interval and increasing the
cap can only increase the exit time. -/
theorem exitAt_mono {T' l' r' : ℝ} (hc : Continuous Y) (ha : a ≤ T) (hT : T ≤ T')
    (hl : l' ≤ l) (hr : r ≤ r') : exitAt Y a T l r ≤ exitAt Y a T' l' r' := by
  by_contra! h
  have ht := exitAt_mem ha Y l r
  have ht' := exitAt_mem (ha.trans hT) Y l' r'
  exact exitAt_outside hc (h.trans_le (ht.2.trans hT))
    (Ioo_subset_Ioo hl hr (before_exit ⟨ht'.1, h⟩))

/-- A continuous path strictly inside on a compact interval has a uniform positive
margin from both ends. -/
theorem path_margin (hc : Continuous Y) (hs : a ≤ s)
    (hy : ∀ t ∈ Icc a s, Y t ∈ Ioo l r) :
    ∃ δ > 0, ∀ t ∈ Icc a s, Y t ∈ Ioo (l + δ) (r - δ) := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) hc.continuousOn
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hc.continuousOn
  have hp : 0 < min (Y u - l) (r - Y v) :=
    lt_min (sub_pos.mpr (hy u hu).1) (sub_pos.mpr (hy v hv).2)
  obtain ⟨δ, hd, hd'⟩ := exists_between hp
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hd'
  refine ⟨δ, hd, fun t ht => ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le (by linarith) (hmin ht)
  · exact lt_of_le_of_lt (hmax ht) (by linarith)

/-- For a continuous path starting in `(l,r)` at `a < T`, inner exits converge
to the capped exit if both sides and the cap approach the original ones, eventually
from inside with caps at least `a`. The sequences need not be monotone. -/
theorem exitAt_tendsto {L R U : ℕ → ℝ} (hc : Continuous Y) (ha : a < T)
    (hY : Y a ∈ Ioo l r) (hL : Tendsto L atTop (𝓝 l)) (hR : Tendsto R atTop (𝓝 r))
    (hU : Tendsto U atTop (𝓝 T))
    (hi : ∀ᶠ n in atTop, a ≤ U n ∧ U n ≤ T ∧ l ≤ L n ∧ R n ≤ r) :
    Tendsto (fun n => exitAt Y a (U n) (L n) (R n)) atTop (𝓝 (exitAt Y a T l r)) := by
  rw [tendsto_order]
  constructor
  · intro s hs
    let q := max a s
    have hq := max_lt (exitAt_gt hc ha hY) hs
    have ht := hq.trans_le (exitAt_mem ha.le Y l r).2
    have hq' : a ≤ q := le_max_left ..
    obtain ⟨δ, hd, hm⟩ := path_margin hc hq'
      ((lt_exitAt_iff hc (show q ∈ Ico a T from ⟨hq', ht⟩)).mp hq)
    filter_upwards [hU.eventually_const_lt ht, hL.eventually_lt_const (lt_add_of_pos_right l hd),
      hR.eventually_const_lt (sub_lt_self r hd)] with n hn hl hr
    apply lt_of_le_of_lt (le_max_right a s)
    rw [lt_exitAt_iff hc (show q ∈ Ico a (U n) from ⟨hq', hn⟩)]
    exact fun p hp => Ioo_subset_Ioo hl.le hr.le (hm p hp)
  · intro s hs
    filter_upwards [hi] with n hn
    exact (exitAt_mono hc hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).trans_lt hs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → ℝ → ℝ}

private theorem inside_measurable {m : MeasurableSpace Ω} (hc : ∀ ω, Continuous (X ω))
    (hm : ∀ t ∈ Icc a s, Measurable[m] (fun ω => X ω t)) (l r : ℝ) :
    MeasurableSet[m] {ω | ∀ t ∈ Icc a s, X ω t ∈ Ioo l r} := by
  let _ : MeasurableSpace Ω := m
  let Z : Ω → C(↥(Icc a s), ℝ) := fun ω => ⟨fun t => X ω t, (hc ω).comp continuous_subtype_val⟩
  have hZ : Measurable[m] Z := ContinuousMap.measurable_iff_eval.mpr fun t => hm _ t.property
  have ho : IsOpen {f : C(↥(Icc a s), ℝ) | range f ⊆ Ioo l r} :=
    ContinuousMap.isOpen_setOfPred_range_subset isOpen_Ioo
  have he : {ω | ∀ t ∈ Icc a s, X ω t ∈ Ioo l r} =
      Z ⁻¹' {f : C(↥(Icc a s), ℝ) | range f ⊆ Ioo l r} := by
    ext ω
    exact ⟨fun h _ ⟨t, ht⟩ => ht ▸ h t t.property,
      fun h t ht => h (show X ω t ∈ range (Z ω) from ⟨⟨t, ht⟩, rfl⟩)⟩
  rw [he]
  exact ho.measurableSet.preimage hZ

/-- At each `s ∈ [a,T]` the event that the exit lies strictly after `s` belongs to
the time-`s.toNNReal` filtration, for continuous paths adapted on the interval. -/
theorem exitAt_live (hc : ∀ ω, Continuous (X ω))
    (hm : ∀ t ∈ Icc a T, Measurable[F t.toNNReal] (fun ω => X ω t)) (l r : ℝ)
    (hs : s ∈ Icc a T) : MeasurableSet[F s.toNNReal] {ω | s < exitAt (X ω) a T l r} := by
  rcases hs.2.eq_or_lt with e|e
  · have he : {ω | s < exitAt (X ω) a T l r} = ∅ := by
      ext ω
      exact iff_of_false (not_lt.mpr ((exitAt_mem (hs.1.trans hs.2) (X ω) l r).2.trans_eq e.symm))
        (notMem_empty _)
    rw [he]
    exact @MeasurableSet.empty Ω (F s.toNNReal)
  · have he : {ω | s < exitAt (X ω) a T l r} = {ω | ∀ t ∈ Icc a s, X ω t ∈ Ioo l r} :=
      Set.ext fun ω => lt_exitAt_iff (hc ω) ⟨hs.1, e⟩
    rw [he]
    exact inside_measurable hc (fun t ht => (hm t ⟨ht.1, ht.2.trans hs.2⟩).mono
      (F.mono (Real.toNNReal_mono ht.2)) le_rfl) l r

/-- The capped exit time is measurable if `a ≤ T` and the paths are continuous and
adapted on `[a,T]`. -/
theorem exitAt_measurable (hc : ∀ ω, Continuous (X ω))
    (hm : ∀ t ∈ Icc a T, Measurable[F t.toNNReal] (fun ω => X ω t)) (ha : a ≤ T) (l r : ℝ) :
    Measurable (fun ω => exitAt (X ω) a T l r) := by
  apply measurable_of_Ioi
  intro s
  rcases lt_or_ge s a with h|h
  · have he : (fun ω => exitAt (X ω) a T l r) ⁻¹' Ioi s = univ := by
      ext ω
      exact iff_of_true (h.trans_le (exitAt_mem ha (X ω) l r).1) (mem_univ _)
    rw [he]
    exact MeasurableSet.univ
  rcases le_or_gt s T with h'|h'
  · exact F.le s.toNNReal _ (exitAt_live hc hm l r ⟨h, h'⟩)
  · have he : (fun ω => exitAt (X ω) a T l r) ⁻¹' Ioi s = ∅ := by
      ext ω
      exact iff_of_false (not_lt.mpr ((exitAt_mem ha (X ω) l r).2.trans h'.le)) (notMem_empty _)
    rw [he]
    exact MeasurableSet.empty

end

end Domains.Biology.CancerGenomics.DetectionDelay
