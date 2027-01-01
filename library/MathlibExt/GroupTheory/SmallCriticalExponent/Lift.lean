/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCriticalExponent.Slices
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Topology.Algebra.ConstMulAction
import MathlibExt.CategoryTheory.Action.FreeActionCopower
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Group

/-!
# Equivariant systems of increments

For a free action choose an equivariant label in the group on each point. We lift local
differences of these labels to the free group on the acting group. The extension step adds
one patch and all its translates. A global labeling in the free group then splits evaluation.
-/

open Filter Set Topology

namespace MathlibExt.LocalIncrement

variable {G X : Type*} [Group G] [MulAction G X]

open CategoryTheory CategoryTheory.ActionCategory in
/-- An equivariant labeling of a free action, derived from `freeActionTwist_comp` by
inverting the twist that sends each point to its chosen orbit representative. -/
public theorem exists_orbit_label (h : ∀ (x : X) (g k : G), g • x = k • x → g = k) :
    ∃ a : X → G, ∀ (g : G) x, a (g • x) = g * a x := by
  have hf (x : X) : Function.Injective (fun g : G => g • x) := fun _ _ => h x _ _
  refine ⟨fun x => (freeActionTwist G X hf x)⁻¹, fun g x => ?_⟩
  let f : (x : ActionCategory G X) ⟶ ((g • x : X) : ActionCategory G X) := ⟨g, rfl⟩
  rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, eq_mul_inv_iff_mul_eq]
  exact (freeActionTwist_comp G X hf f).symm

variable [TopologicalSpace X]

/-- A locally realized lift of the increments of `a` that is invariant as a germ at each point. -/
public structure LiftOn (a : X → G) (d : X → X → FreeGroup G) (s : Set X) : Prop where
  localOn : LocalOn d s
  projects : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, FreeGroup.lift id (d x y) = (a x)⁻¹ * a y
  invariant : ∀ (g : G) x, x ∈ s → ∀ᶠ y in 𝓝 x, d (g • x) (g • y) = d x y

variable {a : X → G} {d : X → X → FreeGroup G} {s u : Set X}

public theorem LiftOn.mono (h : LiftOn a d s) (hu : u ⊆ s) : LiftOn a d u :=
  ⟨fun _ hx => h.localOn _ (hu hx), fun _ hx => h.projects _ (hu hx),
    fun g _ hx => h.invariant g _ (hu hx)⟩

private theorem adjust (h : LiftOn a d s) (b : X → FreeGroup G) :
    ∃ c : X → FreeGroup G, (∀ x, FreeGroup.lift id (c x) = a x) ∧
      ∀ x ∈ s, RealizesAt d b x → RealizesAt d c x := by
  let π : FreeGroup G →* G := FreeGroup.lift id
  refine ⟨fun x => FreeGroup.of (a x * (π (b x))⁻¹) * b x, ?_, ?_⟩
  · intro x
    rw [map_mul, FreeGroup.lift_apply_of, id_eq]
    exact inv_mul_cancel_right _ _
  · intro x hx hb
    filter_upwards [h.projects x hx, hb] with y hy ey
    have he : a y * (π (b y))⁻¹ = a x * (π (b x))⁻¹ := by
      change π (d x y) = _ at hy
      rw [ey, map_mul, hy]
      group
    rw [he, ey, mul_assoc]

variable [ContinuousConstSMul G X]

/-- Add a patch with disjoint translates when its intersection with the old domain has a
single compatible label. Values on the old domain are retained, not just their germs. -/
public theorem LiftOn.extend (h : LiftOn a d s) (ha : ∀ (g : G) x, a (g • x) = g * a x)
    (hs : IsOpen s) (hi : ∀ (g : G) x, x ∈ s → g • x ∈ s) (hu : IsOpen u)
    (hsep : ∀ x (g k : G), g • x ∈ u → k • x ∈ u → g = k)
    (hb : ∃ b, ∀ x ∈ s ∩ u, RealizesAt d b x) :
    ∃ e, LiftOn a e {x | x ∈ s ∨ ∃ g : G, g • x ∈ u} ∧ ∀ x ∈ s, e x = d x := by
  classical
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc, hc'⟩ := adjust h b
  let r (x : X) := if h : ∃ g : G, g • x ∈ u then h.choose else 1
  let e (x : X) := if x ∈ s then d x else fun y => (c (r x • x))⁻¹ * c (r x • y)
  have old (x) (hx : x ∈ s) : e x = d x := ite_eq_left hx
  have chart (g : G) (x : X) (hx : g • x ∈ u) :
      ∀ᶠ y in 𝓝 x, e x y = (c (g • x))⁻¹ * c (g • y) := by
    by_cases hsx : x ∈ s
    · have hg := hi g x hsx
      filter_upwards [h.invariant g x hsx, (continuous_const_smul g).continuousAt.eventually
        (hc' _ hg (hb _ ⟨hg, hx⟩))] with y hy cy
      rw [old x hsx, cy, hy, inv_mul_cancel_left]
    · have hr : r x = g := by
        have h' : ∃ k : G, k • x ∈ u := ⟨g, hx⟩
        unfold r
        rw [dite_eq_left h']
        exact hsep x _ _ h'.choose_spec hx
      exact Eventually.of_forall fun y => by simp only [e, ite_eq_right hsx, hr]
  refine ⟨e, ⟨?_, ?_, ?_⟩, old⟩
  · rintro x (hx | ⟨g, hg⟩)
    · obtain ⟨b, hb⟩ := h.localOn x hx
      refine ⟨b, ?_⟩
      filter_upwards [hs.mem_nhds hx, hb] with y hy by'
      unfold RealizesAt
      rw [old y hy]
      exact by'
    · refine ⟨fun y => c (g • y), ?_⟩
      filter_upwards [(hu.preimage (continuous_const_smul g)).mem_nhds hg] with y hy
      filter_upwards [chart g y hy] with z hz
      rw [hz, mul_inv_cancel_left]
  · rintro x (hx | ⟨g, hg⟩)
    · rw [old x hx]
      exact h.projects x hx
    · filter_upwards [chart g x hg] with y hy
      rw [hy, map_mul, map_inv, hc, hc, ha, ha]
      group
  · rintro k x (hx | ⟨g, hg⟩)
    · rw [old x hx, old _ (hi k x hx)]
      exact h.invariant k x hx
    · have hx : (g * k⁻¹) • k • x ∈ u := by rwa [mul_smul, inv_smul_smul]
      filter_upwards [chart g x hg, (continuous_const_smul k).continuousAt.eventually
        (chart _ _ hx)] with y hy hy'
      rw [hy, hy', mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]

/-- A global invariant lift on a space homeomorphic to a real normed space forces the acting
 group to be free, by splitting the evaluation map from the free group. -/
public theorem LiftOn.isFreeGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : LiftOn a d univ) (ha : ∀ (g : G) x, a (g • x) = g * a x) (e : E ≃ₜ X) :
    IsFreeGroup G := by
  have hi : e '' univ = univ := image_univ.trans e.surjective.range_eq
  have hcv (t : ℝ) : Convex ℝ {x ∈ (univ : Set E) | (0 : E →L[ℝ] ℝ) x = t} := by
    intro x hx y hy p q hp hq he
    exact ⟨trivial, hx.2⟩
  obtain ⟨b, hb⟩ := exists_label (d := d) e isOpen_univ 0 hcv (hi.symm ▸ h.localOn)
  rw [hi] at hb
  obtain ⟨c, hc, hc'⟩ := adjust h b
  have hr (x : X) := hc' x trivial (hb x trivial)
  let f (g : G) (x : X) := c (g • x) * (c x)⁻¹
  have he (g : G) (x : X) : f g x = f g (e 0) := by
    have hlc : IsLocallyConstant (f g) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      filter_upwards [hr y, (continuous_const_smul g).continuousAt.eventually (hr (g • y)),
        h.invariant g y trivial] with z hz hgz hd
      unfold f
      rw [hz, hgz, hd]
      group
    simpa using (hlc.comp_continuous e.continuous).apply_eq_of_preconnectedSpace (e.symm x) 0
  let φ : G →* FreeGroup G := MonoidHom.mk' (fun g => f g (e 0)) (by
    intro g k
    rw [← he g (k • e 0)]
    simp only [f, mul_smul]
    group)
  have hinj : Function.Injective φ := by
    apply Function.LeftInverse.injective (g := FreeGroup.lift (id : G → G))
    intro g
    change FreeGroup.lift id (c (g • e 0) * (c (e 0))⁻¹) = g
    rw [map_mul, map_inv, hc, hc, ha, mul_inv_cancel_right]
  let i := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ eq => hinj (congrArg Subtype.val eq), φ.rangeRestrict_surjective⟩
  exact IsFreeGroup.ofMulEquiv i.symm

end MathlibExt.LocalIncrement
