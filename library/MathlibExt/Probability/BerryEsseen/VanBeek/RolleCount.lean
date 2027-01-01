/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max

/-!
# Counting critical points of an interpolation error

A continuous function vanishing at a prescribed set of interior nodes
and at the right endpoint has a critical point in each intervening gap.
Here critical points include points of nondifferentiability.
If the nodes themselves are critical, a sharp upper bound on the count
rules out any further interior zeros. A nonzero second derivative at
each node then prevents a change of sign there.
-/

public section

namespace BerryEsseen.VanBeek

open scoped Topology

private theorem nonneg_of_tangency {f : ℝ → ℝ} (hf : Continuous f) (h₀ : 0 < f 0)
    (hz : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = 0 → deriv f x = 0 ∧ deriv (deriv f) x ≠ 0) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f x := by
  let u := interior {x | 0 ≤ f x}
  let v := interior {x | f x ≤ 0}
  have hu : ∀ x, 0 < f x → x ∈ u := fun x h => mem_interior_iff_mem_nhds.mpr
    ((hf.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => hy.le)
  have hv : ∀ x, f x < 0 → x ∈ v := fun x h => mem_interior_iff_mem_nhds.mpr
    ((hf.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => hy.le)
  have hcrit : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = 0 → deriv f x = 0 ∧ deriv (deriv f) x ≠ 0 := by
    intro x hx h
    exact hz x ⟨hx.1.lt_of_ne (fun he => h₀.ne' (he.symm ▸ h)), hx.2⟩ h
  have cover : Set.Ico (0 : ℝ) 1 ⊆ u ∪ v := by
    intro x hx
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact Or.inr (hv x h)
    · obtain ⟨hd, hd₂⟩ := hcrit x hx h
      rcases hd₂.lt_or_gt with hneg | hpos
      · have hm := isLocalMax_of_deriv_deriv_neg hneg hd hf.continuousAt
        right
        apply mem_interior_iff_mem_nhds.mpr
        exact hm.mono fun y hy => hy.trans_eq h
      · have hm := isLocalMin_of_deriv_deriv_pos hpos hd hf.continuousAt
        left
        apply mem_interior_iff_mem_nhds.mpr
        exact hm.mono fun y hy => h.symm.trans_le hy
    · exact Or.inl (hu x h)
  intro x hx
  by_contra! h
  obtain ⟨y, hy, hyu, hyv⟩ := isPreconnected_Ico u v isOpen_interior isOpen_interior
    cover ⟨0, ⟨le_rfl, zero_lt_one⟩, hu 0 h₀⟩ ⟨x, hx, hv x h⟩
  have h₁ : ∀ᶠ z in 𝓝 y, f z ≤ 0 := mem_interior_iff_mem_nhds.mp hyv
  have h₂ : ∀ᶠ z in 𝓝 y, 0 ≤ f z := mem_interior_iff_mem_nhds.mp hyu
  have he : f =ᶠ[𝓝 y] fun _ => 0 :=
    (h₁.and h₂).mono fun _ h => le_antisymm h.1 h.2
  apply (hcrit y hy he.eq_of_nhds).2
  rw [he.deriv.deriv_eq]
  simp

/-- Let a continuous real function be positive at zero, vanish at one,
and satisfy `f x = 0` and `deriv f x = 0` at every node of a finite
set `s` in `(0,1)`. Suppose a finite set `t` contains every `x` in
`(0,1)` with `deriv f x = 0`, including every point where `f` is
not differentiable. If `t.card ≤ 2 * s.card` and equality implies
`deriv (deriv f) x ≠ 0` at each node, the function is nonnegative
on `[0,1]`. The count uses
`Finset.card_le_sdiff_of_interleaved` and `exists_deriv_eq_zero`. -/
theorem nonneg_of_critical_count {f : ℝ → ℝ} {s t : Finset ℝ}
    (hf : Continuous f) (h₀ : 0 < f 0) (h₁ : f 1 = 0)
    (hs : ∀ x ∈ s, x ∈ Set.Ioo (0 : ℝ) 1 ∧ f x = 0 ∧ deriv f x = 0)
    (ht : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 0 → x ∈ t)
    (hc : t.card ≤ 2 * s.card)
    (hsimple : t.card = 2 * s.card → ∀ x ∈ s, deriv (deriv f) x ≠ 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
  have count (u : Finset ℝ) (hu : s ⊆ u)
      (hz : ∀ x ∈ u, x ∈ Set.Ioc (0 : ℝ) 1 ∧ f x = 0) :
      u.card + s.card ≤ t.card + 1 := by
    have hi : u.card ≤ (t \ u).card + 1 := by
      apply Finset.card_le_sdiff_of_interleaved
      intro x hx y hy hxy _
      obtain ⟨z, hz', hd⟩ := exists_deriv_eq_zero hxy hf.continuousOn
        ((hz x hx).2.trans (hz y hy).2.symm)
      exact ⟨z, ht z ⟨(hz x hx).1.1.trans hz'.1, hz'.2.trans_le (hz y hy).1.2⟩ hd, hz'⟩
    have hin : s ⊆ t ∩ u := fun x hx => Finset.mem_inter.mpr
      ⟨ht x (hs x hx).1 (hs x hx).2.2, hu hx⟩
    have := Finset.card_le_card hin
    have := Finset.card_sdiff_add_card_inter t u
    omega
  have he : 1 ∉ s := fun h => lt_irrefl _ (hs 1 h).1.2
  have hi : s ⊆ insert 1 s := Finset.subset_insert _ _
  have hz : ∀ x ∈ insert 1 s, x ∈ Set.Ioc (0 : ℝ) 1 ∧ f x = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ⟨⟨zero_lt_one, le_rfl⟩, h₁⟩
    exact ⟨⟨(hs x h).1.1, (hs x h).1.2.le⟩, (hs x h).2.1⟩
  have hc' := count _ hi hz
  rw [Finset.card_insert_of_notMem he] at hc'
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hx'
  · exact h₁.ge
  refine nonneg_of_tangency hf h₀ ?_ x ⟨hx.1, hx'⟩
  intro y hy hyz
  have hm : y ∈ s := by
    by_contra h
    have hi' : y ∉ insert 1 s := by simp [hy.2.ne, h]
    have hmore := count (insert y (insert 1 s)) (hi.trans (Finset.subset_insert _ _)) (by
      intro z hz'
      rcases Finset.mem_insert.mp hz' with rfl | hz'
      · exact ⟨⟨hy.1, hy.2.le⟩, hyz⟩
      exact hz z hz')
    rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem he] at hmore
    omega
  exact ⟨(hs y hm).2.2, hsimple (by omega) y hm⟩

end BerryEsseen.VanBeek
