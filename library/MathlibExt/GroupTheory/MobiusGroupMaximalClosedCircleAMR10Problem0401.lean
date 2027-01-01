/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PSL(2, ℝ) is a maximal closed subgroup of Homeo₊(S¹) (Bestvina, Q 4.1)

M. Bestvina, Questions in Geometric Group Theory, Q 4.1 (de la Harpe): is `PSL₂(ℝ)` a maximal closed
subgroup of `Homeo₊(S¹)`?
-/

module

public import MathlibExt.GroupTheory.MobiusMaximal.Affine
public import MathlibExt.GroupTheory.MobiusMaximal.Approximation
public import MathlibExt.GroupTheory.MobiusMaximal.Orbit

@[expose] public section

namespace MathlibExt.GroupTheory.MobiusGroupMaximalClosedCircleAMR10Problem0401Wanted

/-!
Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q 4.1 (de la Harpe),
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf. UnsolvedMath record UM-01100401
(`AMR-010-0401`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`S¹` is `Circle`. A homeomorphism preserves orientation when it lifts through `t ↦ exp(i t)` to a
strictly increasing map of `ℝ`. `PSL₂(ℝ)` acts on the circle by Möbius maps; conjugating by the
Cayley transform, these are `z ↦ (α z + β)/(β̄ z + ᾱ)` with `|α|² - |β|² = 1`. `Homeo₊(S¹)` carries
the uniform topology (as in Giblin–Markovic); this topology is metrizable, so closedness of a
subgroup `G ≤ Homeo₊(S¹)` is stated with uniformly convergent sequences. Maximality: every closed
`G` with `PSL₂(ℝ) ≤ G ≤ Homeo₊(S¹)` is one of the two. In the full group `Homeo(S¹)` the Möbius
group is not maximal (`PGL₂(ℝ)` lies between), so the orientation-preserving setting matters.

The proof here uses neither classification nor a regularity hypothesis on the extra element.
Cutting at one reduces the problem to interpolation by increasing line maps. Failure to
approximate a finite assignment yields supporting inequalities at both ends of a configuration.
Averaging over scales first forces differentiability, then affine rigidity. The inverse of the
chart carries finite interpolation back to uniform approximation on the circle.
-/

/-- `f` preserves orientation: it lifts through `t ↦ exp(i t)` to a strictly increasing map of
`ℝ`. -/
def IsOrientationPreserving (f : Circle ≃ₜ Circle) : Prop :=
  ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ t : ℝ, f (Circle.exp t) = Circle.exp (F t)

/-- `f` is a Möbius transformation of the circle, `z ↦ (α z + β) / (β̄ z + ᾱ)` with
`|α|² - |β|² = 1`: the action of `PSL(2, ℝ)`, conjugated by the Cayley transform to the unit
circle. -/
def IsMobius (f : Circle ≃ₜ Circle) : Prop :=
  ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧
    ∀ z : Circle, (f z : ℂ) = (α * z + β) / (star β * z + star α)

/-- `G` is closed in `Homeo₊(S¹)` with the uniform topology: every orientation-preserving
homeomorphism that is a uniform limit of elements of `G` lies in `G`. -/
def IsUniformlyClosed (G : Subgroup (Circle ≃ₜ Circle)) : Prop :=
  ∀ (f : ℕ → Circle ≃ₜ Circle) (g : Circle ≃ₜ Circle), (∀ k, f k ∈ G) → IsOrientationPreserving g →
    TendstoUniformly (fun k => ⇑(f k)) ⇑g Filter.atTop → g ∈ G

/-- de la Harpe's question (Bestvina Q 4.1), answered: `PSL(2, ℝ)` is a maximal closed subgroup of
`Homeo₊(S¹)`: a closed subgroup of `Homeo₊(S¹)` containing the Möbius group is the Möbius group
or all of `Homeo₊(S¹)`. -/
def mobiusMaximalClosed : Prop :=
  ∀ G : Subgroup (Circle ≃ₜ Circle), (∀ g ∈ G, IsOrientationPreserving g) → IsUniformlyClosed G →
    (∀ g, IsMobius g → g ∈ G) →
      (∀ g ∈ G, IsMobius g) ∨ ∀ g, IsOrientationPreserving g → g ∈ G

open MobiusMaximal Filter

private lemma eq_of_fix_one {g h : Circle ≃ₜ Circle} (hg : g 1 = 1) (hh : h 1 = 1)
    (he : ∀ x, g (point x) = h (point x)) : g = h := by
  apply Homeomorph.ext
  intro z
  by_cases hz : z = 1
  · rw [hz, hg, hh]
  · simpa only [point_coord hz] using he (coord z)

private lemma rotation (r : Circle) : IsMobius (Homeomorph.mulLeft r) := by
  obtain ⟨f, hf, hp, h⟩ := exists_affine (a := 1) one_pos 0
  have he : f = Homeomorph.refl Circle := eq_of_fix_one hf rfl (fun x => by simp [hp])
  subst f
  exact h r

private lemma rotated {g : Circle ≃ₜ Circle} (hg : IsOrientationPreserving g) (r : Circle) :
    IsOrientationPreserving (Homeomorph.mulLeft r * g) := by
  obtain ⟨F, hm, he⟩ := hg
  obtain ⟨a, rfl⟩ := Circle.exp_surjective r
  refine ⟨fun x => a + F x, fun _ _ h => add_lt_add_right (hm h) a, fun t => ?_⟩
  rw [Homeomorph.mul_apply, he, Circle.exp_add]
  rfl

private lemma increasing {g : Circle ≃ₜ Circle} (hg : IsOrientationPreserving g) (h : g 1 = 1) :
    StrictMono (line g) := by
  obtain ⟨_, hm, he⟩ := hg
  exact line_strictMono h hm he

private def action (G : Subgroup (Circle ≃ₜ Circle)) : Set (ℝ → ℝ) :=
  {h | ∃ g ∈ G, g 1 = 1 ∧ line g = h}

variable {G : Subgroup (Circle ≃ₜ Circle)}

private lemma action_comp : ∀ g ∈ action G, ∀ h ∈ action G, g ∘ h ∈ action G := by
  rintro _ ⟨g, hg, h1, rfl⟩ _ ⟨f, hf, h2, rfl⟩
  refine ⟨g * f, G.mul_mem hg hf, by rw [Homeomorph.mul_apply, h2, h1], ?_⟩
  funext x
  change coord (g (f (point x))) = coord (g (point (line f x)))
  rw [point_line h2]

private lemma action_affine (hM : ∀ g, IsMobius g → g ∈ G) (a b : ℝ) (ha : 0 < a) :
    (fun x => a * x + b) ∈ action G := by
  obtain ⟨f, hf, hp, h⟩ := exists_affine ha b
  have hm : IsMobius f := by simpa only [one_mul, IsMobius] using h 1
  exact ⟨f, hM f hm, hf, funext fun x => by simp [line, hp]⟩

private lemma extra (hG : ∀ g ∈ G, IsOrientationPreserving g) (hM : ∀ g, IsMobius g → g ∈ G)
    {g : Circle ≃ₜ Circle} (hg : g ∈ G) (hne : ¬IsMobius g) :
    ∃ f : ℝ ≃o ℝ, ⇑f ∈ action G ∧ ⇑f.symm ∈ action G ∧
      ¬∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b := by
  let k := Homeomorph.mulLeft (g 1)⁻¹ * g
  have hk : k ∈ G := G.mul_mem (hM _ (rotation _)) hg
  have h1 : k 1 = 1 := inv_mul_cancel _
  let f := StrictMono.orderIsoOfSurjective (line k) (increasing (hG k hk) h1)
    (line_bijective h1).2
  have h2 : k.symm 1 = 1 := k.symm_apply_eq.mpr h1.symm
  refine ⟨f, ⟨k, hk, h1, rfl⟩, ⟨k.symm, G.inv_mem hk, h2, ?_⟩, ?_⟩
  · funext x
    apply f.injective
    rw [f.apply_symm_apply]
    change coord (k (point (line k.symm x))) = x
    rw [point_line h2, k.apply_symm_apply, coord_point]
  · rintro ⟨a, b, ha, he⟩
    obtain ⟨p, hp, hp', h⟩ := exists_affine ha b
    have heq : p = k := by
      apply eq_of_fix_one hp h1
      intro x
      rw [hp', ← he]
      exact point_line h1 x
    subst p
    apply hne
    obtain ⟨α, β, hn, hz⟩ := h (g 1)
    refine ⟨α, β, hn, fun z => ?_⟩
    rw [← hz]
    change (g z : ℂ) = ↑(g 1 * ((g 1)⁻¹ * g z))
    rw [mul_inv_cancel_left]

private lemma approximate (hG : ∀ g ∈ G, IsOrientationPreserving g)
    (hM : ∀ g, IsMobius g → g ∈ G) {g : Circle ≃ₜ Circle} (hg : g ∈ G) (hne : ¬IsMobius g)
    {B : Circle ≃ₜ Circle} (hB : IsOrientationPreserving B) (hb : B 1 = 1) :
    ∃ F : ℕ → Circle ≃ₜ Circle, (∀ n, F n ∈ G) ∧ TendstoUniformly (fun n => ⇑(F n)) ⇑B atTop ∧
      TendstoUniformly (fun n => ⇑(F n).symm) ⇑B.symm atTop := by
  obtain ⟨f, hf, hi, hna⟩ := extra hG hM hg hne
  have hm : ∀ g ∈ action G, StrictMono g := by
    rintro _ ⟨p, hp, h1, rfl⟩
    exact increasing (hG p hp) h1
  have he (n : ℕ) : ∃ p ∈ G, ∀ z : Circle, dist (B z) (p z) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, δ, hδ, htest⟩ := uniform_tests hb (increasing hB hb)
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    obtain ⟨_, ⟨p, hp, h1, rfl⟩, h⟩ := approximate_finite hm action_comp (action_affine hM)
      hf hi hna (line B) (increasing hB hb) s δ hδ
    exact ⟨p, hp, htest p h1 (increasing (hG p hp) h1) h⟩
  choose F hF hu using he
  have ht : TendstoUniformly (fun n => ⇑(F n)) ⇑B atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn z
    exact (hu n z).trans hn
  exact ⟨F, hF, ht, uniform_symm ht⟩

/--
Resolved true: Giblin and Markovic classified the closed transitive subgroups of `Homeo₊(S¹)` that
contain a non-constant continuous path and deduced that `PSL(2, ℝ)` is a maximal closed subgroup of
the group of orientation-preserving circle homeomorphisms (uniform topology), confirming de la
Harpe's conjecture. Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q
4.1 (de la Harpe), https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf; resolution: J.
Giblin and V. Markovic, Classification of continuously transitive circle groups, Geom. Topol. 10
(2006), 1319-1346, arXiv:0903.0180, Theorem 1.3: "PSL(2, ℝ) is a maximal closed subgroup of
Homeo(S¹)", where Homeo(S¹) denotes the group of orientation preserving homeomorphisms with the
uniform topology (Section 1), https://arxiv.org/abs/0903.0180.
-/
public theorem mobiusMaximalClosed_holds : mobiusMaximalClosed := by
  intro G hG hclosed hM
  by_cases h : ∀ g ∈ G, IsMobius g
  · exact .inl h
  push Not at h
  obtain ⟨g, hg, hne⟩ := h
  refine .inr fun p hp => ?_
  let r := Homeomorph.mulLeft (p 1)⁻¹
  have hr : r ∈ G := hM _ (rotation _)
  obtain ⟨F, hF, ht, _⟩ := approximate hG hM hg hne (rotated hp (p 1)⁻¹) (inv_mul_cancel _)
  have hmem : r * p ∈ G := hclosed F _ hF (rotated hp _) ht
  simpa using G.mul_mem (G.inv_mem hr) hmem

end MathlibExt.GroupTheory.MobiusGroupMaximalClosedCircleAMR10Problem0401Wanted
