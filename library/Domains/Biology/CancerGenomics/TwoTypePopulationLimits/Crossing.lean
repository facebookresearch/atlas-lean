/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Counts

/-!
# Exact threshold crossings

A locally finite count is constant just to the right of each time. To control overshoot,
track only possible upward jumps. Adding two counts with disjoint upward jump sets preserves
the unit jump bound; subtracting a nondecreasing count cannot increase an upward jump.
-/

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise

/-- A count on nonnegative time that is locally bounded and right constant, with upward
jumps of at most one after time zero, and only at times in `J`. -/
public structure StepCount (f : ℝ → ℕ) (J : Set ℝ) : Prop where
  /-- A uniform bound up to each horizon. -/
  bound : ∀ T, ∃ N, ∀ t, 0 ≤ t → t ≤ T → f t ≤ N
  /-- Right constancy includes the current value. -/
  right : ∀ t, 0 ≤ t → ∀ᶠ x in 𝓝[≥] t, f x = f t
  /-- The increase from the immediate left is at most one and requires membership in `J`. -/
  left : ∀ t, 0 < t → ∀ᶠ x in 𝓝[<] t, f t ≤ f x + 1 ∧ (f x < f t → t ∈ J)

variable {f g : ℝ → ℕ} {J K : Set ℝ} {s : ℕ → ℝ≥0∞} {b d : ℝ} {w : Ω}

/-- Sum two counts when no positive time can be an upward jump for both. -/
public theorem StepCount.add (hf : StepCount f J) (hg : StepCount g K)
    (hd : ∀ t, 0 < t → t ∈ J → t ∉ K) : StepCount (fun t ↦ f t + g t) (J ∪ K) := by
  constructor
  · intro T
    obtain ⟨N,hN⟩ := hf.bound T
    obtain ⟨M,hM⟩ := hg.bound T
    exact ⟨N + M, fun t ht ht' ↦ Nat.add_le_add (hN t ht ht') (hM t ht ht')⟩
  · intro t ht
    filter_upwards [hf.right t ht, hg.right t ht] with x h h'
    rw [h, h']
  · intro t ht
    filter_upwards [hf.left t ht, hg.left t ht] with x h h'
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨h₃,h₄⟩ := h'
    by_cases hj : f x < f t
    · have h₅ : ¬g x < g t := fun hl ↦ hd t ht (h₂ hj) (h₄ hl)
      exact ⟨by omega, fun _ ↦ Or.inl (h₂ hj)⟩
    · exact ⟨by omega, fun _ ↦ Or.inr (h₄ (by omega))⟩

/-- If `f` is a step count with possible upward jumps in `J` and `g` agrees with `f` on
nonnegative time, then `g` is a step count with possible upward jumps in `J`. -/
public theorem StepCount.congr (hf : StepCount f J) (he : ∀ t, 0 ≤ t → f t = g t) :
    StepCount g J := by
  constructor
  · intro T
    obtain ⟨N,hN⟩ := hf.bound T
    exact ⟨N, fun t ht ht' ↦ (he t ht).symm.trans_le (hN t ht ht')⟩
  · intro t ht
    filter_upwards [hf.right t ht, self_mem_nhdsWithin] with x hx hx'
    rw [← he t ht, ← he x (ht.trans hx'), hx]
  · intro t ht
    filter_upwards [hf.left t ht, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with x hx hx'
    rw [← he t ht.le, ← he x (le_of_lt hx')]
    exact hx

private theorem subtract_count {h : ℝ → ℕ} (hf : StepCount f J) (hg : StepCount g K)
    (hm : Monotone g) (he : ∀ t, 0 ≤ t → h t + g t = f t) : StepCount h J := by
  constructor
  · intro T
    obtain ⟨N,hN⟩ := hf.bound T
    refine ⟨N, fun t ht ht' ↦ ?_⟩
    have := hN t ht ht'
    rw [← he t ht] at this
    exact le_trans (Nat.le_add_right _ _) this
  · intro t ht
    filter_upwards [hf.right t ht, hg.right t ht, self_mem_nhdsWithin] with x h₁ h₂ h₃
    rw [← he t ht, ← he x (ht.trans h₃), h₂] at h₁
    exact Nat.add_right_cancel h₁
  · intro t ht
    filter_upwards [hf.left t ht, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with x h₁ h₂ h₃
    rw [← he t ht.le, ← he x (le_of_lt h₃)] at h₁
    have := hm (le_of_lt h₂)
    exact ⟨by omega, fun _ ↦ h₁.2 (by omega)⟩

private theorem cumulative {ι : Type} (A : Set ι) (e : ι → ℝ)
    (hfin : ∀ t, {i ∈ A | e i ≤ t}.Finite)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, 0 < e i → e i = e j → i = j) :
    StepCount (fun t ↦ {i ∈ A | e i ≤ t}.ncard) (e '' A) := by
  let S := fun t ↦ {i ∈ A | e i ≤ t}
  have hm {x t} (hx : x ≤ t) : S x ⊆ S t := fun _ h ↦ ⟨h.1, h.2.trans hx⟩
  constructor
  · exact fun T ↦ ⟨(S T).ncard, fun _ _ hx ↦ ncard_le_ncard (hm hx) (hfin T)⟩
  · intro t ht
    have h : ∀ᶠ x in 𝓝 t, ∀ i ∈ S (t + 1), t < e i → x < e i := by
      apply (hfin (t + 1)).eventually_all.mpr
      intro i _
      by_cases h : t < e i
      · exact (gt_mem_nhds h : ∀ᶠ x in 𝓝 t, x < e i).mono fun _ hx _ ↦ hx
      · exact Eventually.of_forall fun _ h' ↦ (h h').elim
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one t))] with x hx hx' hx''
    have he : S x = S t := by
      refine Subset.antisymm (fun i hi ↦ ⟨hi.1, le_of_not_gt fun hl ↦ ?_⟩) (hm hx)
      exact (hx' i (hm (le_of_lt hx'') hi) hl).not_ge hi.2
    exact congrArg ncard he
  · intro t ht
    let B := {i ∈ A | e i = t}
    have hB : B.Finite := (hfin t).subset fun _ h ↦ ⟨h.1, h.2.le⟩
    have hc : B.ncard ≤ 1 := (ncard_le_one hB).mpr fun i hi j hj ↦
      hinj i hi.1 j hj.1 (hi.2.symm ▸ ht) (hi.2.trans hj.2.symm)
    have h : ∀ᶠ x in 𝓝 t, ∀ i ∈ S t, e i < t → e i < x := by
      apply (hfin t).eventually_all.mpr
      intro i _
      by_cases h : e i < t
      · exact (lt_mem_nhds h : ∀ᶠ x in 𝓝 t, e i < x).mono fun _ hx _ ↦ hx
      · exact Eventually.of_forall fun _ h' ↦ (h h').elim
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with x hx
    have he : S t ⊆ S x ∪ B := by
      intro i hi
      rcases hi.2.eq_or_lt with h' | h'
      · exact Or.inr ⟨hi.1, h'⟩
      · exact Or.inl ⟨hi.1, (hx i hi h').le⟩
    have hb := (ncard_le_ncard he ((hfin x).union hB)).trans (ncard_union_le _ _)
    refine ⟨hb.trans (Nat.add_le_add_left hc _), fun hj ↦ ?_⟩
    have hp : 0 < B.ncard := by exact Nat.pos_of_ne_zero fun hz ↦ hj.not_ge (by simpa [hz] using hb)
    obtain ⟨i, hi⟩ := (ncard_pos hB).mp hp
    exact ⟨i, hi.1, hi.2⟩

/-- The possible root entry times, excluding inactive indices. -/
@[expose] public def entries (s : ℕ → ℝ≥0∞) : Set ℝ :=
  (fun i ↦ (s i).toReal) '' {i | s i ≠ ⊤}

/-- A locally finite schedule with distinct positive entry times gives a step count of roots. -/
public theorem root_steps (hfin : ∀ t, (roots s t).Finite)
    (hinj : ∀ i j, s i ≠ ⊤ → s j ≠ ⊤ → 0 < (s i).toReal → (s i).toReal = (s j).toReal → i = j) :
    StepCount (fun t ↦ (roots s t).ncard) (entries s) := by
  exact cumulative {i | s i ≠ ⊤} (fun i ↦ (s i).toReal) hfin fun i hi j hj ↦ hinj i j hi hj

private theorem end_steps (hf : LocallyFinite s b d w) (hg : 0 < b + d)
    (he : Function.Injective (finish s b d w)) (k : Bool) :
    StepCount (fun t ↦ (ended s b d w k t).ncard) (range (finish s b d w)) := by
  let A := {c | Born s b d c w ∧ marked b d k (w c).2.1}
  let e := finish s b d w
  have hs (t) : {c ∈ A | e c ≤ t} = ended s b d w k t := by
    ext c
    have ht : start s b d c w ≤ e c := le_add_of_nonneg_right (lifetime_nonneg hg w c)
    change ((Born s b d c w ∧ _) ∧ e c ≤ t) ↔ (Born s b d c w ∧ start s b d c w ≤ t) ∧
      e c ≤ t ∧ marked b d k (w c).2.1
    grind
  have hi := cumulative A e (fun t ↦ by rw [hs]; exact hf.finite_ended k t)
    (fun _ _ _ _ _ h ↦ he h)
  simp only [hs] at hi
  refine ⟨hi.bound, hi.right, fun t ht ↦ ?_⟩
  filter_upwards [hi.left t ht] with x hx
  exact ⟨hx.1, fun h ↦ image_subset_range _ _ (hx.2 h)⟩

/-- With positive total event rate and locally finite births, distinct endpoints, distinct
positive entry times and no positive entry at an endpoint give a step count of live cells. -/
public theorem living_steps (hf : LocallyFinite s b d w) (hg : 0 < b + d)
    (he : Function.Injective (finish s b d w))
    (hinj : ∀ i j, s i ≠ ⊤ → s j ≠ ⊤ → 0 < (s i).toReal → (s i).toReal = (s j).toReal → i = j)
    (hd : ∀ t, 0 < t → t ∈ entries s → t ∉ range (finish s b d w)) :
    StepCount (fun t ↦ (living s b d w t).ncard) (entries s ∪ range (finish s b d w)) := by
  apply subtract_count ((root_steps hf.finite_roots hinj).add (end_steps hf hg he true) hd)
    (end_steps hf hg he false)
  · exact fun _ _ h ↦ Nat.cast_le (α := ℝ) |>.mp (hf.mono_ended false h)
  · intro t _
    have h := hf.balance hg t
    rw [size, eq_sub_iff_add_eq] at h
    exact_mod_cast h

/-- A step count tending to infinity reaches all sufficiently high thresholds exactly at
the first crossing, and those first crossing times tend to infinity. -/
public theorem StepCount.hits (hf : StepCount f J) (h : Tendsto f atTop atTop) :
    let T := fun n : ℕ ↦ sInf {t | 0 ≤ t ∧ n ≤ f t}
    Tendsto T atTop atTop ∧ ∀ᶠ n in atTop, f (T n) = n := by
  intro T
  let S := fun n ↦ {t | 0 ≤ t ∧ n ≤ f t}
  have hn (n) : (S n).Nonempty := by
    obtain ⟨t, ht, ht'⟩ :=
      ((eventually_ge_atTop 0).and (h.eventually (eventually_ge_atTop n))).exists
    exact ⟨t, ht, ht'⟩
  have hb (n) : BddBelow (S n) := ⟨0, fun _ h ↦ h.1⟩
  have hm (n) : T n ∈ S n := by
    have h₀ : 0 ≤ T n := le_csInf (hn n) fun _ h ↦ h.1
    obtain ⟨u, hu, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hf.right (T n) h₀)
    obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt (hn n) hu
    have he : f t = f (T n) := hs ⟨csInf_le (hb n) ht, htu⟩
    exact ⟨h₀, ht.2.trans_eq he⟩
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop.mpr fun u ↦ ?_
    obtain ⟨N,hN⟩ := hf.bound u
    filter_upwards [eventually_gt_atTop N] with n hn'
    exact le_of_not_gt fun h' ↦ hn'.not_ge ((hm n).2.trans (hN _ (hm n).1 h'.le))
  refine ⟨ht, ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n h₀
  have hx' : ∀ᶠ x in 𝓝[<] (T n), x < T n ∧ 0 < x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₀)]
      with x h₂ h₃ using ⟨h₂, h₃⟩
  obtain ⟨x, ⟨h₁, _⟩, h₂, h₃⟩ := ((hf.left _ h₀).and hx').exists
  have hx : f x < n := lt_of_not_ge fun hn' ↦
    (show x < T n from h₂).not_ge (csInf_le (hb n) ⟨le_of_lt h₃, hn'⟩)
  exact le_antisymm (h₁.trans hx) (hm n).2

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
