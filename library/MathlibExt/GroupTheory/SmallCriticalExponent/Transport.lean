/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Group

/-!
# Transport of group-valued increments

An increment `d x y` specifies the difference between labels for `y` near `x`. Only the
transition between two systems of labels is locally constant, not the labels themselves.
We transport a labeling along a homotopy by splicing local labels along its vertical fibers.
-/

open Filter Set Topology
open scoped unitInterval

namespace MathlibExt.LocalIncrement

variable {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group P]

/-- The label `b` realizes the prescribed increments based at `x`. -/
@[expose] public def RealizesAt (d : X → X → P) (b : X → P) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, b y = b x * d x y

/-- Every point of `s` has a neighborhood carrying labels for the increments. -/
@[expose] public def LocalOn (d : X → X → P) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ b, ∀ᶠ y in 𝓝 x, RealizesAt d b y

variable {d : X → X → P} {b c : X → P} {x : X}

public theorem RealizesAt.comp (h : RealizesAt d b x) {f : Y → X} {y : Y}
    (hf : ContinuousAt f y) (hy : f y = x) :
    RealizesAt (fun u v => d (f u) (f v)) (b ∘ f) y := by
  subst x
  exact hf.eventually h

public theorem RealizesAt.transition (hb : RealizesAt d b x) (hc : RealizesAt d c x) :
    ∀ᶠ y in 𝓝 x, b y * (c y)⁻¹ = b x * (c x)⁻¹ := by
  filter_upwards [hb, hc] with y hy hz
  rw [hy, hz]
  group

private theorem change_label (hb : ∀ᶠ y in 𝓝 x, RealizesAt d b y) (k : P)
    (he : ∀ᶠ y in 𝓝 x, c y = k * b y) : ∀ᶠ y in 𝓝 x, RealizesAt d c y := by
  filter_upwards [hb, he.eventually_nhds] with y hy ey
  filter_upwards [hy, ey] with z hz ez
  rw [ez, ey.self_of_nhds, hz, mul_assoc]

private theorem vertical {D : I × Y → I × Y → P} (h : LocalOn D univ) (y : Y) :
    ∃ b, ∀ᶠ z in 𝓝 y, ∀ t : I, RealizesAt D b (t, z) := by
  classical
  let U (b : I × Y → P) := {t : I | ∀ᶠ p in 𝓝 (t, y), RealizesAt D b p}
  have ho (b) : IsOpen (U b) :=
    (isOpen_setOfPred_eventually_nhds (p := RealizesAt D b)).preimage
      (continuous_id.prodMk continuous_const)
  obtain ⟨t, h0, hm, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    fun r _ => mem_iUnion.mpr (h (r, y) trivial)
  have aux (n : ℕ) : ∃ b, ∀ r ≤ t n, r ∈ U b := by
    induction n with
    | zero =>
      obtain ⟨b, hb⟩ := h (0, y) trivial
      refine ⟨b, fun r hr => ?_⟩
      rw [h0] at hr
      rwa [le_antisymm hr (unitInterval.nonneg r)]
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := hsub n
      have B : ∀ᶠ p in 𝓝 (t n, y), RealizesAt D b p := hb _ le_rfl
      have C : ∀ᶠ p in 𝓝 (t n, y), RealizesAt D c p :=
        hc ⟨le_rfl, hm (Nat.le_succ _)⟩
      let k := b (t n, y) * (c (t n, y))⁻¹
      refine ⟨fun p => if p.1 ≤ t n then b p else k * c p, fun r hr => ?_⟩
      rcases lt_trichotomy r (t n) with hl | rfl | hg
      · apply change_label (hb _ hl.le) 1
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hl)] with p hp
        simp only [ite_eq_left (le_of_lt hp), one_mul]
      · apply change_label B 1
        filter_upwards [B.self_of_nhds.transition C.self_of_nhds] with p hp
        simp only [one_mul]
        split
        · rfl
        · change b p * (c p)⁻¹ = k at hp
          rw [← hp, inv_mul_cancel_right]
      · apply change_label (hc ⟨hg.le, hr⟩) k
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hg)] with p hp
        exact ite_eq_right (not_le.mpr hp)
  obtain ⟨b, hb⟩ := aux N
  obtain ⟨u, v, _, hv, hu, hy, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := I)) (isCompact_singleton (x := y))
    (isOpen_setOfPred_eventually_nhds (p := RealizesAt D b)) (by
      rintro ⟨r, z⟩ ⟨_, hz⟩
      change z = y at hz
      subst z
      exact hb r (by rw [hN N le_rfl]; exact unitInterval.le_one r))
  refine ⟨b, ?_⟩
  filter_upwards [hv.mem_nhds (hy rfl)] with z hz r
  exact (show ∀ᶠ p in 𝓝 (r, z), RealizesAt D b p from
    huv (show (r, z) ∈ u ×ˢ v from ⟨hu trivial, hz⟩)).self_of_nhds

/-- If increments are locally realized along a homotopy, a labeling at time zero
can be transported to a labeling at time one. -/
public theorem transport {s : Set X} (h : LocalOn d s) (f : I × Y → X)
    (hf : Continuous f) (hs : ∀ p, f p ∈ s)
    (h0 : ∃ a, ∀ y, RealizesAt (fun u v => d (f (0, u)) (f (0, v))) a y) :
    ∃ a, ∀ y, RealizesAt (fun u v => d (f (1, u)) (f (1, v))) a y := by
  let D (p q : I × Y) := d (f p) (f q)
  have hD : LocalOn D univ := by
    intro p _
    obtain ⟨b, hb⟩ := h _ (hs p)
    refine ⟨b ∘ f, ?_⟩
    filter_upwards [hf.continuousAt.eventually hb] with q hq
    exact hq.comp hf.continuousAt rfl
  choose b hb using vertical hD
  obtain ⟨a, ha⟩ := h0
  refine ⟨fun y => a y * ((b y (0, y))⁻¹ * b y (1, y)), fun y => ?_⟩
  have hB (t : I) : ∀ᶠ z in 𝓝 y, b y (t, z) = b y (t, y) * D (t, y) (t, z) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually ((hb y).self_of_nhds t)
  filter_upwards [hb y, ha y, hB 0, hB 1] with z hz haz e₀ e₁
  have hc : IsLocallyConstant (fun t : I => b z (t, z) * (b y (t, z))⁻¹) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually
      (((hb z).self_of_nhds t).transition (hz t))
  have he := hc.apply_eq_of_preconnectedSpace 1 0
  have he' : b z (1, z) = b z (0, z) * (b y (0, z))⁻¹ * b y (1, z) :=
    (mul_inv_eq_iff_eq_mul.mp he)
  change a z = a y * D (0, y) (0, z) at haz
  rw [he', haz, e₀, e₁]
  dsimp [D]
  group

end MathlibExt.LocalIncrement
