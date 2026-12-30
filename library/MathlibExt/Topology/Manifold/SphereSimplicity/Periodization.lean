/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.Slab
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodizing a perturbation on a slab

Paste translates of the strip map and of its inverse. The two covers have
different seams. On the image side the common inverse height is zero.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set

variable {E : Type*}

theorem continuous_shift [TopologicalSpace E] (s : ℝ) : Continuous (shift (E := E) s) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem shift_add (s t : ℝ) (x : E × ℝ) : shift s (shift t x) = shift (t + s) x :=
  Prod.ext rfl (add_assoc ..)

@[simp] theorem shift_zero (x : E × ℝ) : shift 0 x = x := Prod.ext rfl (add_zero _)

/-- Given a continuous height function `u` on a product with the line and a closed
cover indexed by integers with `|u x - 4k| ≤ 5` on piece `k`, self-maps continuous on
their pieces and agreeing on overlaps paste to a continuous self-map by
`LocallyFinite.continuous`. -/
theorem paste_strips [TopologicalSpace E] {u : E × ℝ → ℝ} (hu : Continuous u)
    (s : ℤ → Set (E × ℝ)) (f : ℤ → E × ℝ → E × ℝ)
    (cover : ∀ x, ∃ k, x ∈ s k) (closed : ∀ k, IsClosed (s k))
    (bound : ∀ k x, x ∈ s k → |u x - 4 * k| ≤ 5) (cont : ∀ k, ContinuousOn (f k) (s k))
    (agree : ∀ k j, k < j → ∀ x ∈ s k, x ∈ s j → f k x = f j x) :
    ∃ g, Continuous g ∧ ∀ k, EqOn g (f k) (s k) := by
  choose i hi using cover
  let g x := f (i x) x
  have eq : ∀ k, EqOn g (f k) (s k) := by
    intro k x hx
    rcases lt_trichotomy (i x) k with h | h | h
    · exact agree _ _ h x (hi x) hx
    · unfold g; rw [h]
    · exact (agree _ _ h x hx (hi x)).symm
  have lf : LocallyFinite s := by
    intro x
    refine ⟨u ⁻¹' Ioo (u x - 1) (u x + 1),
      hu.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by grind) (by grind)),
      (finite_Icc ⌈(u x - 6) / 4⌉ ⌊(u x + 6) / 4⌋).subset ?_⟩
    rintro k ⟨y, hy, hy'⟩
    have h := bound k y hy
    change u x - 1 < u y ∧ u y < u x + 1 at hy'
    exact ⟨Int.ceil_le.mpr (by grind), Int.le_floor.mpr (by grind)⟩
  exact ⟨g, lf.continuous (eq_univ_of_forall fun x => mem_iUnion.mpr (⟨i x, hi x⟩)) closed
    (fun k => (cont k).congr (eq k)), eq⟩

/-- For every real `t`, some integer `k` satisfies `0 ≤ t - 4 * k ≤ 4`,
by `existsUnique_sub_zsmul_mem_Ico`. -/
theorem strip_index (t : ℝ) : ∃ k : ℤ, 0 ≤ t - 4 * k ∧ t - 4 * k ≤ 4 := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 4) t 0
  simp only [Set.mem_Ico, zero_add, zsmul_eq_mul, mul_comm (k : ℝ)] at hk
  exact ⟨k, hk.1, hk.2.le⟩

theorem adjacent_strips {k j : ℤ} {t : ℝ} (lt : k < j)
    (hk : t - 4 * k ≤ 5) (hj : -1 ≤ t - 4 * j) : j = k + 1 := by
  by_contra h
  have : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
  grind

namespace Slab

variable [MetricSpace E] (p : Slab E)

private lemma tile_closed : IsClosed p.tile := by
  let s : Set (E × ℝ) := {x | -1 ≤ x.2 ∧ x.2 ≤ 5}
  have hs : IsClosed s := isClosed_Icc.preimage continuous_snd
  have h₀ : ContinuousOn p.g s := p.cg.mono (by
    intro x hx
    change |x.2| ≤ 10
    obtain ⟨_, _⟩ := hx
    grind)
  have h₁ : ContinuousOn (p.g ∘ shift (-4)) s :=
    p.cg.comp (continuous_shift _).continuousOn (by
      intro x hx
      change |(shift (-4) x).2| ≤ 10
      obtain ⟨_, _⟩ := hx
      rw [shift_snd]
      grind)
  have hc := (hs.isClosed_le (continuousOn_const (c := (0 : ℝ))) h₀.snd).inter
    (hs.isClosed_le h₁.snd (continuousOn_const (c := (0 : ℝ))))
  convert hc using 1
  ext x
  simp only [tile, mem_inter_iff, mem_ofPred_eq, Function.comp_apply, s]
  tauto

private lemma tile_cover (x : E × ℝ) : ∃ k : ℤ, shift (-4 * k) x ∈ p.tile := by
  obtain ⟨k, hl, hu⟩ := strip_index x.2
  let y := shift (-4 * k) x
  have hy : y.2 = x.2 + -4 * k := rfl
  have h₀ := p.height_g y (by grind)
  have hs := shift_snd (-4) y
  have h₄ := p.height_g (shift (-4) y) (by grind)
  by_cases low : (p.g y).2 < 0
  · refine ⟨k - 1, ?_⟩
    rw [show -4 * ((k - 1 : ℤ) : ℝ) = -4 * (k : ℝ) + 4 by push_cast; ring, ← shift_add]
    have := shift_snd 4 y
    have := p.height_g (shift 4 y) (by grind)
    change shift 4 y ∈ p.tile
    simp only [tile, mem_ofPred_eq, shift_add, add_neg_cancel, shift_zero]
    grind
  by_cases high : 0 < (p.g (shift (-4) y)).2
  · refine ⟨k + 1, ?_⟩
    rw [show -4 * ((k + 1 : ℤ) : ℝ) = -4 * (k : ℝ) + -4 by push_cast; ring, ← shift_add]
    have := shift_snd (-4) (shift (-4) y)
    have := p.height_g (shift (-4) (shift (-4) y)) (by grind)
    change shift (-4) y ∈ p.tile
    simp only [tile, mem_ofPred_eq]
    grind
  exact ⟨k, show y ∈ p.tile from ⟨by grind, by grind, by grind⟩⟩


private lemma paste_band :
    ∃ f, Continuous f ∧ ∀ (k : ℤ) (x : E × ℝ), shift (-4 * k - 4) x ∈ strip E →
      f x = shift (4 * k) (p.band (shift (-4 * k - 4) x)) := by
  apply paste_strips continuous_snd (fun k => shift (-4 * k - 4) ⁻¹' strip E)
    (fun k x => shift (4 * k) (p.band (shift (-4 * k - 4) x)))
  · intro x
    obtain ⟨k, hk⟩ := strip_index x.2
    exact ⟨k, by simp only [mem_preimage, strip, mem_ofPred_eq, shift_snd]; grind⟩
  · exact fun k => isClosed_Icc.preimage (continuous_shift (E := E) (-4 * k - 4)).snd
  · intro k x hx
    simp only [mem_preimage, strip, mem_ofPred_eq, shift_snd] at hx
    grind
  · exact fun k => (continuous_shift _).comp_continuousOn
      (p.continuousOn_band.comp (continuous_shift _).continuousOn (fun _ h => h))
  intro k j lt x hk hj
  simp only [mem_preimage, strip, mem_ofPred_eq, shift_snd] at hk hj
  have ej := adjacent_strips (t := x.2) lt (by grind) (by grind)
  have eq : (j : ℝ) = k + 1 := by exact_mod_cast ej
  rw [p.top _ (by rw [shift_snd]; grind), p.bottom _ (by rw [shift_snd]; grind),
    shift_add, shift_add, show 4 + 4 * (k : ℝ) = 4 * j by grind,
    show -4 * (j : ℝ) - 4 + 4 = -4 * k - 4 by grind]

private lemma seam (z : E × ℝ) (h : -1 ≤ z.2 ∧ z.2 ≤ 5) (hz : (p.g z).2 = 0) :
    p.unband (shift 4 z) = p.g z ∧ p.unband z = shift (-4) (p.g z) := by
  have h₁ := p.unband_band (p.g z) ⟨by grind, by grind⟩
  have h₂ := p.unband_band (shift (-4) (p.g z))
    ⟨by rw [shift_snd]; grind, by rw [shift_snd]; grind⟩
  rw [p.top _ (by grind), p.right _ (by grind)] at h₁
  rw [p.bottom _ (by rw [shift_snd]; grind), shift_add, neg_add_cancel,
    shift_zero, p.right _ (by grind)] at h₂
  exact ⟨h₁, h₂⟩

private lemma paste_unband :
    ∃ g, Continuous g ∧ ∀ (k : ℤ) (x : E × ℝ), shift (-4 * k) x ∈ p.tile →
      g x = shift (4 * k + 4) (p.unband (shift (-4 * k) x)) := by
  apply paste_strips continuous_snd (fun k => shift (-4 * k) ⁻¹' p.tile)
    (fun k x => shift (4 * k + 4) (p.unband (shift (-4 * k) x))) p.tile_cover
  · exact fun k => p.tile_closed.preimage (continuous_shift _)
  · intro k x hx
    have h := (show shift (-4 * k) x ∈ p.tile from hx).1
    rw [shift_snd] at h
    grind
  · exact fun k => (continuous_shift _).comp_continuousOn
      (p.continuousOn_unband.comp (continuous_shift _).continuousOn (fun _ h => h))
  intro k j lt x hk hj
  change shift (-4 * k) x ∈ p.tile at hk
  change shift (-4 * j) x ∈ p.tile at hj
  have h₁ := hk.1
  have h₂ := hj.1
  rw [shift_snd] at h₁ h₂
  have ej := adjacent_strips (t := x.2) lt (by grind) (by grind)
  have eq : (j : ℝ) = k + 1 := by exact_mod_cast ej
  have he : shift (-4 * k) x = shift 4 (shift (-4 * j) x) := by
    rw [shift_add, show -4 * (j : ℝ) + 4 = -4 * k by grind]
  have h₃ := hk.2.2
  rw [he, shift_add  (-4) 4, add_neg_cancel, shift_zero] at h₃
  obtain ⟨a, b⟩ := p.seam _ hj.1 (le_antisymm h₃ hj.2.1)
  rw [he, a, b, shift_add, show -4 + (4 * (j : ℝ) + 4) = 4 * k + 4 by grind]


/-- The forward map of a slab extends from the collar `|x.2| ≤ 1/10` to a
homeomorphism of the product with displacement at most thirteen. -/
theorem periodize (p : Slab E) :
    ∃ e : (E × ℝ) ≃ₜ (E × ℝ), (∀ x, dist (e x) x ≤ 13) ∧
      ∀ x, |x.2| ≤ 1 / 10 → e x = p.f x := by
  obtain ⟨f, cf, ef⟩ := p.paste_band
  obtain ⟨g, cg, eg⟩ := p.paste_unband
  have cover (x : E × ℝ) : ∃ k : ℤ, shift (-4 * k - 4) x ∈ strip E := by
    obtain ⟨k, hk⟩ := strip_index x.2
    exact ⟨k, by simp only [strip, mem_ofPred_eq, shift_snd]; grind⟩
  have left : Function.LeftInverse g f := by
    intro x
    obtain ⟨k, hk⟩ := cover x
    have h : shift (-4 * k) (f x) = p.band (shift (-4 * k - 4) x) := by
      rw [ef k x hk, shift_add, show 4 * (k : ℝ) + -4 * k = 0 by ring, shift_zero]
    rw [eg k _ (h.symm ▸ p.band_mem _ hk : shift (-4 * k) (f x) ∈ p.tile),
      h, p.unband_band _ hk, shift_add, show -4 * (k : ℝ) - 4 + (4 * k + 4) = 0 by ring,
      shift_zero]
  have right : Function.RightInverse g f := by
    intro y
    obtain ⟨k, hk⟩ := p.tile_cover y
    have h : shift (-4 * k - 4) (g y) = p.unband (shift (-4 * k) y) := by
      rw [eg k y hk, shift_add, show 4 * (k : ℝ) + 4 + (-4 * k - 4) = 0 by ring, shift_zero]
    have hm := (p.unband_mem_iff _ hk.1).mpr hk
    rw [ef k _ (by rw [h]; exact hm), h, p.band_unband _ hk.1, shift_add,
      show -4 * (k : ℝ) + 4 * k = 0 by ring, shift_zero]
  refine ⟨⟨⟨f, g, left, right⟩, cf, cg⟩, ?_, ?_⟩
  · intro x
    change dist (f x) x ≤ 13
    obtain ⟨k, hk⟩ := cover x
    have h := p.dist_band _ hk
    rw [ef k x hk, Prod.dist_eq, max_le_iff, Real.dist_eq, shift_snd]
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, shift_snd] at h
    exact ⟨h.1.trans (by grind), by grind⟩
  intro x hx
  change f x = p.f x
  rcases le_total 0 x.2 with h | h
  · have a := ef 0 x (by simp only [strip, mem_ofPred_eq, shift_snd, Int.cast_zero]; grind)
    simp only [Int.cast_zero, mul_zero, zero_sub, shift_zero] at a
    rw [a, p.bottom _ (by rw [shift_snd]; grind), shift_add, neg_add_cancel, shift_zero]
  · have a := ef (-1) x (by
      simp only [strip, mem_ofPred_eq, shift_snd, Int.cast_neg, Int.cast_one]; grind)
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, sub_self, shift_zero] at a
    rw [a, p.top x hx, shift_add, add_neg_cancel, shift_zero]

end Slab
end MathlibExt.Topology.Manifold.SphereSimplicity
