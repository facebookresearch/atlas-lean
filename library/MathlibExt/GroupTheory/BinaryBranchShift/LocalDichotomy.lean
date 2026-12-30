/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.DeepInner

/-!
# The two cases for deep rigid subgroups

Suppose an automorphism of a finite-index subgroup has fourth power
the identity. Deep rigid subgroups either commute with their images or
are fixed pointwise by the square. Comparability with an image forces
equality by finite order. In the equality case the conjugating letter
on the matched subtree has square one.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

variable {A : Type} [Group A]

/-- The fourth power of the automorphism acts trivially. -/
def Fourth (s : MulAut A) := ∀ x, s (s (s (s x))) = x

/-- Forward closure of a subgroup implies invariance under an automorphism
whose fourth power is the identity. -/
theorem Fourth.invariant {s : MulAut A} (h : Fourth s) {R : Subgroup A}
    (hR : ∀ x ∈ R, s x ∈ R) (x : A) : s x ∈ R ↔ x ∈ R := by
  refine ⟨fun hx => ?_, hR x⟩
  simpa only [h x] using hR _ (hR _ (hR _ hx))

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {v w : List Bool}

private theorem apart_image (h : Fourth s) (p : Matches s v w) (hn : v ≠ w) : Apart v w := by
  constructor
  · intro hp
    have hl : rigid H w ≤ rigid H v := rigid_le.mpr hp
    have he : Matches s v v := matches_of_mem (h.invariant fun _ hx => hl ((p.mem _).mpr hx))
    exact hn (he.unique p)
  · intro hp
    have hl : rigid H v ≤ rigid H w := rigid_le.mpr hp
    have hh (x : H) (hx : s x ∈ rigid H w) : x ∈ rigid H w := hl ((p.mem x).mp hx)
    have he : Matches s w w := by
      apply matches_of_mem
      intro x
      exact ⟨hh x, fun hx => hh _ (hh _ (hh _ (by rw [h x]; exact hx)))⟩
    exact hn (p.symm.unique he.symm)

omit [H.FiniteIndex] in
private theorem fixed_square {D : Cut s} (p : Chart D) (he : p.src = p.dst)
    {g : Γ} (hg : Small g) (ha : p.aut = MulAut.conj g⁻¹) (x : H)
    (hx : x ∈ rigid H p.src) : s (s x) = x := by
  have hm : Matches s p.src p.src := by
    have hm := p.matched
    rwa [← he] at hm
  have h1 := (hm.mem x).mpr hx
  have h2 := (hm.mem _).mpr h1
  have hu : atVertex (s (s x)).val p.src = atVertex x.val p.src := by
    have hx' := p.induced x (Supported.fixes hx)
    have hy' := p.induced _ (Supported.fixes h1)
    rw [← he] at hx' hy'
    rw [← hy', ← hx', ha]
    obtain ⟨i, rfl⟩ := hg
    rw [← MulAut.mul_apply, ← map_mul, inv_gen, gen_sq, map_one]
    rfl
  have hs := (section_eq_iff (Supported.fixes h2) (Supported.fixes hx)).mp hu
  have ht := (rigid H p.src).mul_mem h2 ((rigid H p.src).inv_mem hx)
  exact mul_inv_eq_one.mp (Subtype.ext (Supported.eq_one ht hs))

/-- For an automorphism of a finite-index subgroup with fourth power
one, each sufficiently deep rigid subgroup commutes with its image
or the square of the automorphism fixes it pointwise. -/
theorem deep_dichotomy (h : Fourth s) :
    ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length →
      (∀ x ∈ rigid H v, ∀ y ∈ rigid H v, Commute x (s y)) ∨
      (∀ x ∈ rigid H v, s (s x) = x) := by
  obtain ⟨D⟩ := has_cut s
  obtain ⟨n, hn⟩ := Chart.deep_inner D
  refine ⟨n, fun v hv => ?_⟩
  obtain ⟨p, g, rfl, hg, ha⟩ := hn v hv
  by_cases he : p.src = p.dst
  · exact Or.inr (fixed_square p he hg ha)
  exact Or.inl fun x hx y hy =>
    rigid_commute (apart_image h p.matched he) hx ((p.matched.mem y).mpr hy)

end MathlibExt.GroupTheory.BinaryBranchShift
