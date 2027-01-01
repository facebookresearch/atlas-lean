/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.Matching

/-!
# Automorphisms on matched sections

Matches intertwine the two actions. In a finite-index subgroup they identify the vertex
stabilizers, and identify the kernels on the respective subtrees by commutation. With
full sections at both vertices this induces an automorphism of the binary group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

variable {H : Subgroup Γ} {s : MulAut H} {v w : List Bool} {g h : Γ}

/-- Conjugating by a group element tests support at its translated vertex. -/
theorem supported_conj_iff : Supported (g * h * g⁻¹) v ↔ Supported h (act g v) := by
  constructor
  · intro p
    simpa [mul_assoc] using p.conj g
  · intro p
    simpa using p.conj g⁻¹

/-- A match transports all translates by the two corresponding elements. -/
theorem Matches.translate (p : Matches s v w) (g : H) :
    Matches s (act g.val v) (act (s g).val w) := by
  apply matches_of_mem
  intro x
  change Supported (s x).val _ ↔ Supported x.val _
  rw [← supported_conj_iff, ← supported_conj_iff]
  have hh := p.mem (g * x * g⁻¹)
  rw [map_mul, map_mul, map_inv] at hh
  exact hh

/-- Matches send pointwise fixation to pointwise fixation for an
automorphism of a finite-index subgroup. -/
theorem Matches.silent [H.FiniteIndex] (p : Matches s v w) {g : H}
    (h : Silent g.val v) : Silent (s g).val w := by
  apply silent_of_rigid
  intro y hy
  obtain ⟨x, rfl⟩ := s.surjective y
  exact (commute_silent h ((p.mem x).mp hy)).map s.toMonoidHom

/-- Matches send vertex stabilizers into vertex stabilizers when the
ambient subgroup has finite index. -/
theorem Matches.fixes [H.FiniteIndex] (p : Matches s v w) {g : H}
    (h : act g.val v = v) : act (s g).val w = w := by
  have he := p.translate g
  rw [h] at he
  exact he.unique p

/-- For two elements fixing a vertex, equality of sections there
is equivalent to pointwise fixation by their quotient. -/
theorem section_eq_iff (hg : act g v = v) (hh : act h v = v) :
    atVertex g v = atVertex h v ↔ Silent (g * h⁻¹) v := by
  constructor
  · rintro he _ ⟨t, rfl⟩
    have hx : act g (v ++ t) = act h (v ++ t) := by rw [act_append, act_append, hg, hh, he]
    rw [act_mul, hx, undo]
  intro hp
  apply act_ext
  intro t
  have he := congrArg (act h) (hp _ (List.prefix_append v t))
  rw [← act_mul, inv_mul_cancel_right, act_append, act_append, hg, hh] at he
  exact List.append_cancel_left he

/-- On elements fixing the source vertex, applying `σ` to the source section gives the target
section of the image under `s`. -/
def Induced (s : MulAut H) (v w : List Bool) (σ : MulAut Γ) : Prop :=
  ∀ g : H, act g.val v = v → σ (atVertex g.val v) = atVertex (s g).val w

/-- A match with full sections at both ends in a finite-index subgroup
induces an automorphism of the binary group. -/
theorem Matches.induced [H.FiniteIndex] (p : Matches s v w)
    (hf : FullSection H v) (hk : FullSection H w) :
    ∃ σ : MulAut Γ, Induced s v w σ := by
  have hl (x : Γ) : ∃ g : H, act g.val v = v ∧ atVertex g.val v = x := by
    obtain ⟨g, hg, he, hx⟩ := hf x
    exact ⟨⟨g, hg⟩, he, hx⟩
  choose j hj he using hl
  let f (x : Γ) := atVertex (s (j x)).val w
  have hiff (x y : H) (hx : act x.val v = v) (hy : act y.val v = v) :
      atVertex x.val v = atVertex y.val v ↔ atVertex (s x).val w = atVertex (s y).val w := by
    rw [section_eq_iff hx hy, section_eq_iff (p.fixes hx) (p.fixes hy)]
    constructor
    · intro h
      have ht := p.silent (g := x * y⁻¹) h
      rw [map_mul, map_inv] at ht
      exact ht
    · intro h
      have ht := p.symm.silent (g := s x * (s y)⁻¹) h
      rw [map_mul, map_inv, s.symm_apply_apply, s.symm_apply_apply] at ht
      exact ht
  have hn (x : H) (hx : act x.val v = v) : f (atVertex x.val v) = atVertex (s x).val w :=
    (hiff _ _ (hj _) hx).mp (he _)
  have hi : Function.Injective f := by
    intro x y h
    exact (he x).symm.trans (((hiff _ _ (hj x) (hj y)).mpr h).trans (he y))
  have ho : Function.Surjective f := by
    intro y
    obtain ⟨g, hg, hf', he'⟩ := hk y
    obtain ⟨x, hx⟩ := s.surjective ⟨g, hg⟩
    have hfix : act (s x).val w = w := by rw [hx]; exact hf'
    have hp := p.symm.fixes hfix
    rw [s.symm_apply_apply] at hp
    exact ⟨_, (hn x hp).trans (by rw [hx]; exact he')⟩
  refine ⟨{ Equiv.ofBijective f ⟨hi, ho⟩ with map_mul' := ?_ }, hn⟩
  intro x y
  change f (x * y) = f x * f y
  have hxy : act (j x * j y).val v = v := by rw [Subgroup.coe_mul, act_mul, hj, hj]
  have ht := hn _ hxy
  rw [Subgroup.coe_mul, atVertex_mul, hj, he, he, map_mul, Subgroup.coe_mul,
    atVertex_mul, p.fixes (hj x)] at ht
  exact ht

end MathlibExt.GroupTheory.BinaryBranchShift
