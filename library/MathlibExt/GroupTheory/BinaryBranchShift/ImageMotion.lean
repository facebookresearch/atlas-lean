/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.SupportOrder

/-!
# Images of rigid subgroups

For an automorphism of a finite-index subgroup, the images of rigid
subgroups of one level have a common finite-index normalizer.
Deep enough subtrees therefore see activity from at most one
of these images. Applying this to the inverse automorphism confines the
image of each sufficiently deep rigid subgroup to a prescribed depth.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {H : Subgroup Γ} {v w : List Bool} {s : MulAut H}

/-- The image of a rigid subgroup under an automorphism. -/
def region (s : MulAut H) (v : List Bool) : Subgroup H :=
  (rigid H v).map s.toMonoidHom

/-- Membership in the image subgroup is equivalent to support of the inverse image at the
original vertex. -/
theorem mem_region {x : H} : x ∈ region s v ↔ s.symm x ∈ rigid H v := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, s.apply_symm_apply x⟩

/-- An image element belongs to the transported rigid subgroup exactly
when the original element belongs to the rigid subgroup. -/
theorem apply_region {x : H} : s x ∈ region s v ↔ x ∈ rigid H v := by
  rw [mem_region, s.symm_apply_apply]

/-- Transported disjoint rigid subgroups commute elementwise. -/
theorem region_commute (h : Apart v w) {x y : H} (hx : x ∈ region s v)
    (hy : y ∈ region s w) : Commute x y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact (rigid_commute h ha hb).map s.toMonoidHom

/-- Conjugating an image element by `g` on the right gives an element of the image subgroup for
the vertex translated by the inverse image of `g`. -/
theorem region_conj {x : H} (hx : x ∈ region s v) (g : H) :
    g⁻¹ * x * g ∈ region s (act (s.symm g).val v) := by
  rw [mem_region, map_mul, map_mul, map_inv]
  exact Supported.conj (mem_region.mp hx) (s.symm g).val

/-- Images of the rigid subgroups on level `n` are all normalized by the
image of the level stabilizer. -/
theorem region_stable (s : MulAut H) {n : ℕ} (hv : v.length = n) :
    Stable ((level H n).comap s.symm.toMonoidHom) (region s v) := by
  intro k hk x hx
  have he : act (s.symm k).val v = v := hk v hv
  exact he ▸ region_conj hx k

variable [H.FiniteIndex]

/-- For an automorphism of a finite-index subgroup and a fixed source level, beyond a common
target depth, activity of any one image subgroup at a vertex forces its centralizer to fix that
subtree pointwise. -/
theorem uniform_silence (s : MulAut H) (n : ℕ) :
    ∃ d : ℕ, ∀ v : List Bool, v.length = n → ∀ w : List Bool, d ≤ w.length →
      Active (region s v) w → ∀ g : H, (∀ x ∈ region s v, Commute g x) → Silent g.val w := by
  let K := (level H n).comap s.symm.toMonoidHom
  have := nested_index K
  obtain ⟨d, hd⟩ := deep_full (K.map H.subtype)
  exact ⟨d, fun _ hv _ hw ha _ hc => (region_stable s hv).silent (hd _ hw) ha hc⟩

private theorem silent_other {x : H} (h : ¬ Active (region s.symm w) v)
    (hx : x ∈ region s v) : Silent x.val w := by
  apply silent_of_rigid
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hx
  have hc := commute_silent (inactive_iff.mp h (s.symm y) (apply_region.mpr hy)) hz
  simpa using hc.symm.map s.toMonoidHom

/-- For an automorphism of a finite-index subgroup and a depth `n`, the image of each
sufficiently deep rigid subgroup lies in a single rigid subgroup at depth `n`. -/
theorem confine (s : MulAut H) (n : ℕ) :
    ∃ d : ℕ, ∀ v : List Bool, d ≤ v.length →
      ∃ w : List Bool, w.length = n ∧ region s v ≤ rigid H w := by
  obtain ⟨d, hd⟩ := uniform_silence s.symm n
  refine ⟨d, fun v hv => ?_⟩
  have he : ∃ w : List Bool, w.length = n ∧ Active (region s.symm w) v := by
    by_contra! he'
    obtain ⟨x, _, hx, hn⟩ := nested_rigid (⊤ : Subgroup H) v
    have hs := (apply_region (s := s)).mpr hx
    let w := List.replicate n true
    have hw : w.length = n := by simp [w]
    have ht : Supported (s x).val w :=
      supported_of_silent fun t ht _ => silent_other (he' t (ht.trans hw)) hs
    have hu : s x = 1 := Subtype.ext (ht.eq_one (silent_other (he' w hw) hs))
    exact hn (congrArg H.subtype (s.injective (hu.trans (map_one s).symm)))
  obtain ⟨w, hw, ha⟩ := he
  refine ⟨w, hw, fun x hx => supported_of_silent fun t ht hne => silent_other ?_ hx⟩
  apply inactive_iff.mpr
  intro y hy
  exact hd w hw v hv ha y fun _ hz =>
    region_commute (apart_of_ne ht hne) hy hz

end MathlibExt.GroupTheory.BinaryBranchShift
