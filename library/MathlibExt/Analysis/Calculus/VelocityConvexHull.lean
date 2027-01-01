/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The chord slope among the velocities of a curve

A curve can return to its starting point without ever stopping. In finite dimensions its
interior velocities nevertheless have zero in the relative interior of their convex hull.
More generally the same assertion holds for the chord slope of a curve with any endpoints.
-/

public section

open Set Filter
open scoped Topology

namespace VelocityConvexHull

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ v : ℝ → E} {a b : ℝ}

/-- **The chord slope belongs to the closed convex hull of the interior velocities.**
For a curve continuous on $[a,b]$ with $a<b$ and differentiable on $(a,b)$ in a real normed
space, $(\gamma(b)-\gamma(a))/(b-a)$ belongs to the closure of the convex hull of the values
$\gamma'(t)$ with $a<t<b$. Neither continuity of the velocity nor completeness is assumed.

Lebl's Exercise 8.4.4 poses the unit-circle counterexample to a vector-valued Rolle theorem. This
convex-hull replacement for arbitrary curves and endpoints is derived here.

Source: [Jiří Lebl, *Basic Analysis II* (v6.3, §8.4, Exercise 8.4.4, p. 50)][lebl2026basic2]. -/
theorem slope_mem_closure (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    slope γ a b ∈ closure (convexHull ℝ (v '' Ioo a b)) := by
  by_contra h
  obtain ⟨L, r, hL, hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure
    isClosed_closure h
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (L ∘ γ) (L ∘ v) hab
    (L.continuous.comp_continuousOn hc) (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hd t ht))
  have hv := hL _ (subset_closure (subset_convexHull ℝ _ (mem_image_of_mem v ht)))
  simp only [slope_def_module, map_smul, map_sub, smul_eq_mul] at hr
  change L (v t) = (L (γ b) - L (γ a)) / (b-a) at he
  rw [div_eq_inv_mul] at he; linarith

private theorem support_constant (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) (L : E →L[ℝ] ℝ)
    (hL : ∀ t ∈ Ioo a b, L (v t) ≤ L (slope γ a b)) :
    ∀ t ∈ Ioo a b, L (v t) = L (slope γ a b) := by
  let m := L (slope γ a b)
  let g (t : ℝ) := L (γ t) - t * m
  have hg (t) (ht : t ∈ Ioo a b) : HasDerivAt g (L (v t) - m) t := by
    change HasDerivAt ((L ∘ γ) - fun t : ℝ => t * m) _ t
    simpa using (L.hasFDerivAt.comp_hasDerivAt t (hd t ht)).sub ((hasDerivAt_id t).mul_const m)
  have hc' : ContinuousOn g (Icc a b) := (L.continuous.comp_continuousOn hc).sub
    (continuous_id.mul continuous_const).continuousOn
  have hanti : AntitoneOn g (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) hc'
    (fun t ht => (hg t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    (fun t ht => sub_nonpos.mpr (hL t (by simpa only [interior_Icc] using ht)))
  have hba : g b = g a := by
    have H := congrArg L (sub_smul_slope γ a b)
    change L ((b-a) • slope γ a b) = L (γ b - γ a) at H
    rw [map_smul, map_sub] at H; dsimp [g, m]; change (b-a) * _ = _ at H; linarith
  have flat : EqOn g (fun _ => g a) (Icc a b) := fun t ht => le_antisymm
    (hanti (left_mem_Icc.mpr hab.le) ht ht.1) (hba ▸ hanti ht (right_mem_Icc.mpr hab.le) ht.2)
  intro t ht
  have H := (flat.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)).deriv_eq
  rw [(hg t ht).deriv, deriv_const] at H; exact sub_eq_zero.mp H

private theorem interior_of_support [FiniteDimensional ℝ E] {C : Set E} {x : E}
    (hc : Convex ℝ C) (hn : C.Nonempty) (hx : x ∈ closure C)
    (hr : ∀ L : E →L[ℝ] ℝ, (∀ y ∈ C, L y ≤ L x) → ∀ y ∈ C, L y = L x) :
    x ∈ intrinsicInterior ℝ C := by
  let A := affineSpan ℝ C
  have hxA : x ∈ A := closure_minimal (subset_affineSpan ℝ C) A.isClosed_of_finiteDimensional hx
  let p : A := ⟨x, hxA⟩
  let _ : Nonempty A := ⟨p⟩
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ p
  let S : Set A.direction := e ⁻¹' ((↑) ⁻¹' C : Set A)
  have hS : Convex ℝ S := hc.affine_preimage (A.subtype.comp e.toAffineEquiv.toAffineMap)
  obtain ⟨_, q, hq, rfl⟩ := hn.intrinsicInterior hc
  have hpre : e ⁻¹' interior ((↑) ⁻¹' C : Set A) = interior S := by
    simpa only [S, AffineIsometryEquiv.coe_toHomeomorph] using
      e.toHomeomorph.preimage_interior ((fun z : A => (z : E)) ⁻¹' C)
  have hSint : (interior S).Nonempty := ⟨e.symm q, by rw [← hpre]; simpa using hq⟩
  suffices h0 : (0 : A.direction) ∈ interior S by
    rw [← hpre] at h0; exact ⟨e 0, h0, by change (0 : E) + x = x; simp⟩
  by_contra hout
  obtain ⟨l, hne, hl⟩ := geometric_hahn_banach_of_nonempty_interior_point hS hout hSint
  obtain ⟨L, hext, -⟩ := exists_extension_norm_eq A.direction l
  have upper : ∀ y ∈ C, L y ≤ L x := by
    intro y hy
    let d : A.direction := ⟨y-x, A.vsub_mem_direction (subset_affineSpan ℝ C hy) hxA⟩
    have hmem : d ∈ S := by change y - x + x ∈ C; simpa using hy
    have H := hl d hmem; rw [← hext, map_zero] at H; change L (y-x) ≤ 0 at H
    simpa only [map_sub, sub_nonpos] using H
  have ker : S ⊆ (LinearMap.ker l.toLinearMap : Set A.direction) := by
    intro z hz; change (z : E) + x ∈ C at hz
    have H := hr L upper _ hz; rw [map_add] at H
    change l z = 0; rw [← hext]; linarith
  have htop := (LinearMap.ker l.toLinearMap).eq_top_of_nonempty_interior'
    (hSint.mono (interior_mono ker))
  exact hne (ContinuousLinearMap.ext fun z => LinearMap.congr_fun (LinearMap.ker_eq_top.mp htop) z)

/-- **The finite-dimensional chord slope lies in the relative interior of the velocity hull.**
For a curve in a finite-dimensional real normed space, continuous on $[a,b]$ and differentiable
on $(a,b)$ with $a<b$, the chord slope lies in the interior of the convex hull of the interior
velocities relative to their affine span. This is the actual hull, not just its closure; the
velocity need not be continuous or bounded.

Lebl's Exercise 8.4.4 exhibits a closed curve without a stationary point. The relative-interior
result for general curves is derived here.

Source: [Jiří Lebl, *Basic Analysis II* (v6.3, §8.4, Exercise 8.4.4, p. 50)][lebl2026basic2]. -/
theorem slope_mem_intrinsicInterior [FiniteDimensional ℝ E] (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    slope γ a b ∈ intrinsicInterior ℝ (convexHull ℝ (v '' Ioo a b)) := by
  have hn : (v '' Ioo a b).Nonempty := (nonempty_Ioo.mpr hab).image _
  apply interior_of_support (convex_convexHull ℝ _) (hn.mono (subset_convexHull ℝ _))
    (slope_mem_closure hab hc hd)
  intro L hL
  have he := support_constant hab hc hd L (fun t ht => hL _ (subset_convexHull ℝ _ ⟨t, ht, rfl⟩))
  apply convexHull_min (t := {z | L z = L (slope γ a b)})
  · rintro _ ⟨t, ht, rfl⟩; exact he t ht
  · exact (convex_singleton (L (slope γ a b))).linear_preimage L.toLinearMap

/-- **A chord slope is a positive average of at most dimension plus one interior velocities.**
If a curve in a $d$-dimensional real normed space is continuous on $[a,b]$, $a<b$, and has a
derivative at each interior time, then its chord slope is a convex combination of at most
$d+1$ affinely independent velocities sampled at interior times. All the coefficients are
strictly positive and sum to one. For a closed curve their weighted sum is zero.

Lebl's Exercise 8.4.4 asks why the scalar Rolle conclusion fails for the circle. The finite
certificate for arbitrary curves follows here using Carathéodory's theorem.

Source: [Jiří Lebl, *Basic Analysis II* (v6.3, §8.4, Exercise 8.4.4, p. 50)][lebl2026basic2]. -/
theorem positive_velocity_certificate [FiniteDimensional ℝ E] (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    ∃ (ι : Type u) (_ : Fintype ι) (t : ι → ℝ) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, t i ∈ Ioo a b) ∧
      AffineIndependent ℝ (v ∘ t) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • v (t i) = slope γ a b := by
  obtain ⟨ι, hι, z, w, hz, hi, hw, hone, hs⟩ := eq_pos_convex_span_of_mem_convexHull
    (intrinsicInterior_subset (slope_mem_intrinsicInterior hab hc hd))
  choose t ht he using fun i => hz (mem_range_self i)
  have hcard := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨ι, hι, t, w, hcard, ht, by simpa [Function.comp_def, he] using hi, hw, hone,
    by simpa only [he] using hs⟩

end VelocityConvexHull
