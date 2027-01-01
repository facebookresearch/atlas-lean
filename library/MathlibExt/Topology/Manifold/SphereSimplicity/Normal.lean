/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.Translation
public import MathlibExt.Topology.Manifold.SphereSimplicity.Compression
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Normal subgroups and displaced balls

A nonidentity element moves the center of a suitable chart. Dilate its
displaced neighborhood, compress both factors of the translation commutator
inside it, and recover the commutator by normality.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set Filter OnePoint Metric _root_.Topology
open scoped commutatorElement

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma compressed_commutator {r : ℝ} (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) :
    ∃ a b : (E × ℝ) ≃ₜ (E × ℝ), (∀ x, 2 * r ≤ ‖x‖ → a x = x) ∧
      (∀ x, 2 * r ≤ ‖x‖ → b x = x) ∧ ⁅a, b⁆ = f := by
  obtain ⟨F, T, hF, hT, he⟩ := translate_commutator hr f hf
  obtain ⟨a, ha, ha'⟩ := compression hr F hF
  obtain ⟨b, hb, hb'⟩ := compression hr T hT
  have hi (x) : a.symm (compress r x) = compress r (F.symm x) := by
    rw [a.symm_apply_eq, ha, F.apply_symm_apply]
  have hj (x) : b.symm (compress r x) = compress r (T.symm x) := by
    rw [b.symm_apply_eq, hb, T.apply_symm_apply]
  refine ⟨a, b, ha', hb', ?_⟩
  apply Homeomorph.ext
  intro x
  rcases lt_or_ge ‖x‖ (2 * r) with hx | hx
  · obtain ⟨y, rfl⟩ := mem_compress_range hr hx
    have h : ⁅a, b⁆ (compress r y) = compress r (⁅F, T⁆ y) := by
      simp only [commutatorElement_def, Homeomorph.mul_apply, Homeomorph.inv_apply, hj, hi, hb, ha]
    rw [h, he]
    rcases lt_or_ge ‖y‖ r with hy | hy
    · rw [compress_eq hr hy.le, compress_eq hr (support_image f hf hy).le]
    have h' : r ≤ ‖compress r y‖ := by
      by_contra! hl
      have eq := compress_injective hr (compress_eq hr hl.le)
      exact hl.not_ge (eq.symm ▸ hy)
    rw [hf y hy, hf _ h']
  · have hi' := a.symm_apply_eq.mpr (ha' x hx).symm
    have hj' := b.symm_apply_eq.mpr (hb' x hx).symm
    simp only [commutatorElement_def, Homeomorph.mul_apply, Homeomorph.inv_apply,
      hj', hi', hb' x hx, ha' x hx, hf x (by linarith)]

private lemma double_commutator {G : Type*} [Group G] (N : Subgroup G) (f g k : G) (hk : k ∈ N)
    (hf : ∀ a ∈ N, f * a * f⁻¹ ∈ N) (hg : ∀ a ∈ N, g * a * g⁻¹ ∈ N)
    (h : Commute (k * f⁻¹ * k⁻¹) g) : ⁅f, g⁆ ∈ N := by
  have hh : ⁅f, k⁆ ∈ N := N.mul_mem (hf _ hk) (N.inv_mem hk)
  have h' : ⁅⁅f, k⁆, g⁆ ∈ N := by
    rw [commutatorElement_def]
    simpa [mul_assoc] using N.mul_mem hh (hg _ (N.inv_mem hh))
  suffices he : ⁅⁅f, k⁆, g⁆ = ⁅f, g⁆ by rwa [← he]
  rw [show ⁅f, k⁆ = f * (k * f⁻¹ * k⁻¹) by simp [commutatorElement_def, mul_assoc]]
  rw [commutatorElement_def, commutatorElement_def, mul_assoc f _ g, h.eq]
  group

variable [TopologicalSpace X]

omit [NormedSpace ℝ E] in
private lemma moved (c : OnePoint E ≃ₜ X) {k : X ≃ₜ X} (hk : k ≠ 1) :
    ∃ x : E, k (c x) ≠ c x := by
  by_contra! hf
  apply hk
  apply Homeomorph.ext
  intro x
  obtain ⟨y, rfl⟩ := c.surjective x
  revert y
  rw [OnePoint.forall]
  refine ⟨?_, hf⟩
  change k (c ∞) = c ∞
  obtain ⟨y, he⟩ := c.surjective (k (c ∞))
  by_cases h : y = ∞
  · exact he.symm.trans (congrArg c h)
  obtain ⟨z, rfl⟩ := ne_infty_iff_exists.mp h
  exact (coe_ne_infty z (c.injective (k.injective ((hf z).trans he)))).elim

omit [NormedSpace ℝ E] in
private lemma commute_of_displaced (c : OnePoint E ≃ₜ X) (k : X ≃ₜ X) {R : ℝ}
    (hd : ∀ x y : E, ‖x‖ < R → ‖y‖ < R → k (c x) ≠ c y)
    (a b : E ≃ₜ E) (ha : ∀ x, R ≤ ‖x‖ → a x = x) (hb : ∀ x, R ≤ ‖x‖ → b x = x) :
    Commute (k * (plane c a)⁻¹ * k⁻¹) (plane c b) := by
  let A := k * (plane c a)⁻¹ * k⁻¹
  let B := plane c b
  have fixed (x : X) (h : ∀ z : E, ‖z‖ < R → x ≠ c z) : plane c b x = x := by
    obtain ⟨y, rfl⟩ := c.surjective x
    by_cases hy : y = ∞
    · rw [hy, plane_infty]
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.mp hy
    rw [plane_coe, hb z (le_of_not_gt (fun hz => h z hz rfl))]
  have disj : Equiv.Perm.Disjoint A.toEquiv B.toEquiv := by
    intro x
    obtain ⟨y, rfl⟩ := k.surjective x
    change A (k y) = k y ∨ B (k y) = k y
    simp only [A, Homeomorph.mul_apply, Homeomorph.inv_apply, k.symm_apply_apply]
    obtain ⟨z, rfl⟩ := c.surjective y
    by_cases hz : z = ∞
    · left
      rw [hz, (plane c a).symm_apply_eq.mpr (plane_infty c a).symm]
    obtain ⟨x, rfl⟩ := ne_infty_iff_exists.mp hz
    rcases lt_or_ge ‖x‖ R with hx | hx
    · exact Or.inr (fixed _ (fun y hy => hd x y hx hy))
    left
    rw [(plane c a).symm_apply_eq.mpr (by rw [plane_coe, ha x hx])]
  exact Homeomorph.ext (fun x => DFunLike.congr_fun disj.commute.eq x)


variable [T2Space X] [TopologicalSpace (X ≃ₜ X)] (ht : IsInducing (observes X))
  (N : Subgroup (X ≃ₜ X)) (hn : ∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N)

include ht hn in
private lemma displace (c : OnePoint E ≃ₜ X) (k : X ≃ₜ X) (hk : k ∈ N)
    (hm : k (c (0 : E)) ≠ c (0 : E)) {R : ℝ} (hR : 0 < R) :
    ∃ l ∈ N, ∀ x y : E, ‖x‖ < R → ‖y‖ < R → l (c x) ≠ c y := by
  obtain ⟨U, V, hu, hv, hd⟩ := t2_separation_nhds hm
  have hc := c.continuous.comp (continuous_coe (X := E))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp (inter_mem
    ((k.continuous.comp hc).continuousAt.preimage_mem_nhds hu)
    (hc.continuousAt.preimage_mem_nhds hv))
  let s := R / ε
  have hs : 0 < s := by unfold s; positivity
  let d : E ≃ₜ E := Homeomorph.smulOfNeZero s hs.ne'
  have small (x : E) (hx : ‖x‖ < R) : d.symm x ∈ ball 0 ε := by
    change dist (s⁻¹ • x) 0 < ε
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      inv_mul_lt_iff₀ hs, show s * ε = R from div_mul_cancel₀ _ hε.ne']
    exact hx
  refine ⟨_, hn (plane c d) (dilation_mem_component ht c s hs) k hk, ?_⟩
  intro x y hx hy he
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, ← map_inv, plane_coe,
    ← (plane c d).eq_symm_apply] at he
  have he' : k (c (d.symm x)) = c (d.symm y) := by
    rw [← Homeomorph.inv_apply, ← map_inv, plane_coe] at he
    exact he
  have hu' : k (c (d.symm x)) ∈ U := (h (small x hx)).1
  rw [he'] at hu'
  exact Set.disjoint_left.mp hd hu' (h (small y hy)).2

include ht hn in
theorem fixed_near_mem (c : OnePoint (E × ℝ) ≃ₜ X) (k : X ≃ₜ X) (hk : k ∈ N) (hne : k ≠ 1)
    (g : X ≃ₜ X) (hg : ∀ᶠ x in 𝓝 (c ∞), g x = x) : g ∈ N := by
  obtain ⟨z, hz⟩ := moved c hne
  let b := (Homeomorph.addLeft z).onePointCongr.trans c
  have h₀ : b (0 : E × ℝ) = c z := by simp [b]
  have hm : k (b (0 : E × ℝ)) ≠ b (0 : E × ℝ) := by rwa [h₀]
  obtain ⟨f, r, hr, hf, rfl⟩ := plane_of_fixed_near b g hg
  obtain ⟨a, d, ha, hd, he⟩ := compressed_commutator hr f hf
  obtain ⟨l, hl, hdis⟩ := displace ht N hn b k hk hm (show 0 < 2 * r by positivity)
  have ha' := bounded_mem_component ht b a (dist_of_support a (by positivity) ha)
  have hd' := bounded_mem_component ht b d (dist_of_support d (by positivity) hd)
  rw [← he, map_commutatorElement]
  exact double_commutator N _ _ l hl (hn _ ha') (hn _ hd')
    (commute_of_displaced b l hdis a d ha hd)

end MathlibExt.Topology.Manifold.SphereSimplicity
