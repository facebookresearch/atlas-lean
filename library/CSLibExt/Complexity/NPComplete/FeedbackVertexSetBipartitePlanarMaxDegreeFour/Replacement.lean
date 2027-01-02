/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Drawing
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Replacing vertices by small disks

The local drawing in each unit disk meets each outgoing ray at its assigned vertex.
Scale all the disks by one sufficiently small positive radius. A link between two disks
is the part of the old segment left after truncating it at the two boundary points.
-/

open Set Filter Topology
open NormedSpace renaming normalize → dir

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

variable {V U : Type} {R : V → V → Prop} {S : U → U → Prop} {p : V → ℂ} {q : U → ℂ}
  {f : U → V} {a b c d : U}

/-- A vertex replacement projects strokes to strokes. Within each fiber the offsets give a
clear drawing in the closed unit disk. An edge leaving a disk starts on its outgoing ray. -/
public structure Replacement (R : V → V → Prop) (p : V → ℂ) (S : U → U → Prop)
    (f : U → V) (q : U → ℂ) : Prop where
  project : ∀ ⦃a b⦄, Stroke S a b → Stroke R (f a) (f b)
  bounded : ∀ a, ‖q a‖ ≤ 1
  separate : ∀ ⦃a b c d⦄, Stroke S a b → Stroke S c d → f a = f b → f a = f c → f c = f d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → Disjoint (segment ℝ (q a) (q b)) (segment ℝ (q c) (q d))
  ray : ∀ ⦃a b⦄, Stroke S a b → f a ≠ f b → q a = dir (p (f b) - p (f a))

namespace Replacement

private noncomputable def shift (p : V → ℂ) (f : U → V) (q : U → ℂ) (t : ℝ) (a : U) :=
  p (f a) + t • q a

private def Tight (p : V → ℂ) (t : ℝ) := ∀ v w, v ≠ w → 2 * t < ‖p w - p v‖

private theorem truncated {x y z : ℂ} {t : ℝ} (ht : 0 < t) (h : 2 * t < ‖y - x‖)
    (hz : z ∈ segment ℝ (x + t • dir (y - x)) (y + t • dir (x - y))) :
    z ∈ segment ℝ x y ∧ (‖z - x‖ ≤ t → z = x + t • dir (y - x)) := by
  let u := dir (y - x)
  have h0 : 0 < ‖y - x‖ := by linarith
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp h0)
  have hd : ‖y - x‖ • u = y - x := NormedSpace.norm_smul_normalize _
  rw [show x - y = -(y - x) by abel, NormedSpace.normalize_neg, segment_eq_image'] at hz
  obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hz
  let r := t + s * (‖y - x‖ - 2 * t)
  have hr : t ≤ r := le_add_of_nonneg_right (mul_nonneg hs (by linarith))
  have hr' : r ≤ ‖y - x‖ := by unfold r; nlinarith
  have he : x + t • u + s • (y + t • (-u) - (x + t • u)) = x + r • u := by
    have hv : y + t • (-u) - (x + t • u) = (‖y - x‖ - 2 * t) • u := by
      rw [sub_smul, hd]
      module
    rw [hv, ← mul_smul, add_assoc, ← add_smul]
  change x + t • u + s • (y + t • (-u) - (x + t • u)) ∈ segment ℝ x y ∧ _
  rw [he, segment_eq_image']
  constructor
  · refine ⟨r / ‖y - x‖, ⟨div_nonneg (ht.le.trans hr) h0.le, (div_le_one h0).mpr hr'⟩, ?_⟩
    change x + (r / ‖y - x‖) • (y - x) = _
    rw [div_eq_mul_inv, mul_smul]
    rfl
  · intro hz
    change ‖x + t • u + s • (y + t • (-u) - (x + t • u)) - x‖ ≤ t at hz
    rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht.le.trans hr), hu,
      mul_one] at hz
    change x + t • u + s • (y + t • (-u) - (x + t • u)) = x + t • u
    rw [he, le_antisymm hz hr]

private theorem inside (H : Replacement R p S f q) {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hs : Tight p t) (hab : Stroke S a b)
    (hx : x ∈ segment ℝ (shift p f q t a) (shift p f q t b)) (h : ‖x - p (f a)‖ ≤ t) :
    ∃ e, Stroke S a e ∧ f a = f e ∧ (e = a ∨ e = b) ∧
      ∃ z ∈ segment ℝ (q a) (q e), x = p (f a) + t • z := by
  unfold shift at hx
  by_cases he : f a = f b
  · rw [← he, segment_eq_image'] at hx
    obtain ⟨s, hs', rfl⟩ := hx
    refine ⟨b, hab, he, .inr rfl, q a + s • (q b - q a), ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨s, hs', rfl⟩
    · dsimp only
      module
  · rw [H.ray hab he, H.ray hab.symm (Ne.symm he)] at hx
    refine ⟨a, .inl rfl, rfl, .inl rfl, q a, left_mem_segment ℝ _ _, ?_⟩
    rw [H.ray hab he]
    exact (truncated ht (hs _ _ he) hx).2 h

private theorem outside (H : Replacement R p S f q) {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hs : Tight p t) (hab : Stroke S a b)
    (hx : x ∈ segment ℝ (shift p f q t a) (shift p f q t b)) (h : t < ‖x - p (f a)‖) :
    f a ≠ f b ∧ x ∈ segment ℝ (p (f a)) (p (f b)) := by
  have near (i : U) : shift p f q t i ∈ Metric.closedBall (p (f i)) t := by
    rw [Metric.mem_closedBall, dist_eq_norm, shift, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (H.bounded _)
  have hn : f a ≠ f b := by
    intro he
    have h' := (convex_closedBall _ _).segment_subset (near a) (he ▸ near b) hx
    exact h.not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using h')
  unfold shift at hx
  rw [H.ray hab hn, H.ray hab.symm hn.symm] at hx
  exact ⟨hn, (truncated ht (hs _ _ hn) hx).1⟩

private theorem same_disk (hp : Clear R p) (H : Replacement R p S f q) {t : ℝ} (ht : 0 < t)
    (hs : Tight p t) (hab : Stroke S a b) (hcd : Stroke S c d) (he : f a = f c)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ (shift p f q t a) (shift p f q t b))
      (segment ℝ (shift p f q t c) (shift p f q t d)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases le_or_gt ‖x - p (f a)‖ t with h | h
  · obtain ⟨i, hi, hi', hei, z, hz, ez⟩ := H.inside ht hs hab hx h
    obtain ⟨j, hj, hj', hej, u, hu, eu⟩ := H.inside ht hs hcd hy (by rwa [← he])
    rw [← he] at eu
    have eq : z = u := smul_right_injective ℂ ht.ne' (add_left_cancel (ez.symm.trans eu))
    have dis := H.separate hi hj hi' he hj' hac (by grind) (by grind) (by grind)
    exact Set.disjoint_left.mp dis hz (eq.symm ▸ hu)
  · obtain ⟨ha, hz⟩ := H.outside ht hs hab hx h
    obtain ⟨hc, hu⟩ := H.outside ht hs hcd hy (by rwa [← he])
    have hne : f b ≠ f d := by
      intro hb
      have eq : q a = q c := by rw [H.ray hab ha, H.ray hcd hc, he, hb]
      have dis := H.separate (.inl rfl) (.inl rfl) rfl he rfl hac hac hac hac
      simp [eq] at dis
    have hd := H.project hcd
    rw [← he] at hu hd
    rw [hp.common (H.project hab) hd hne hz hu, sub_self, norm_zero] at h
    exact ht.asymm h

/-- For a finite replacement of a clear drawing there is a positive radius at which shifting
all vertices by the scaled offsets again gives a clear drawing. -/
public theorem exists_clear [Finite V] [Finite U] (hp : Clear R p) (H : Replacement R p S f q) :
    ∃ t : ℝ, 0 < t ∧ Clear S (fun a => p (f a) + t • q a) := by
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tight p t := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases h : v = w
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.inj.ne (Ne.symm h)))
    filter_upwards [(eventually_lt_nhds (half_pos hn)).filter_mono nhdsWithin_le_nhds]
      with t ht using fun _ => by linarith
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), Clear S (shift p f q t) := by
    unfold Clear
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    by_cases h : Stroke S a b ∧ Stroke S c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · obtain ⟨hab, hcd, hac, had, hbc, hbd⟩ := h
      by_cases he : f a = f c ∨ f a = f d ∨ f b = f c ∨ f b = f d
      · filter_upwards [pos, small] with t ht hs
        intro _ _ _ _ _ _
        rcases he with he | he | he | he
        · exact same_disk hp H ht hs hab hcd he hac had hbc hbd
        · rw [segment_symm _ (shift p f q t c)]
          exact same_disk hp H ht hs hab hcd.symm he had hac hbd hbc
        · rw [segment_symm _ (shift p f q t a)]
          exact same_disk hp H ht hs hab.symm hcd he hbc hbd hac had
        · rw [segment_symm _ (shift p f q t a), segment_symm _ (shift p f q t c)]
          exact same_disk hp H ht hs hab.symm hcd.symm he hbd hbc had hac
      push Not at he
      have cont (i : U) : Continuous (fun t => shift p f q t i) := by unfold shift; fun_prop
      have dis := small_disjoint (cont a) (cont b) (cont c) (cont d)
        (by simpa [shift] using hp (H.project hab) (H.project hcd) he.1 he.2.1 he.2.2.1 he.2.2.2)
      exact dis.mono fun _ h' _ _ _ _ _ _ => h'
    · exact Eventually.of_forall fun _ ha hb hc hd he hf => (h ⟨ha, hb, hc, hd, he, hf⟩).elim
  exact (pos.and ok).exists

end Replacement

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
