/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.LocallyConvex.Separation
import MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The faces reached by a planar harmonic map

The planar harmonic maximum principle `eqOn_of_isMaxOn_complex`, applied to scalar projections,
forces the image of a harmonic map into every supporting hyperplane it touches. In finite
dimension an affinely spanning harmonic image lies in the interior of its own convex hull.
-/

public section

open Set Metric Real InnerProductSpace

namespace HarmonicImageFaces

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set ℂ} {f : ℂ → F}

/-- **A harmonic image stays in any supporting hyperplane that it touches.**
Let $U$ be open and connected in the plane and $f:U\to F$ harmonic, with $F$ a real normed
space. If $\ell$ is a continuous linear functional with $\ell(f(z))\le m$ throughout $U$
and $\ell(f(p))=m$ for some $p\in U$, then $\ell(f(z))=m$ throughout $U$.

Source: proved here. -/
theorem supporting_face (hU : IsOpen U) (hconn : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (φ : F →L[ℝ] ℝ) {m : ℝ} (hb : ∀ z ∈ U, φ (f z) ≤ m) {p : ℂ} (hp : p ∈ U)
    (he : φ (f p) = m) : EqOn (φ ∘ f) (fun _ => m) U := by
  have h := MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple.eqOn_of_isMaxOn_complex hU
    hconn (hf.comp_CLM φ) hp (fun z hz => (hb z hz).trans_eq he.symm)
  simpa only [Function.comp_apply, he] using h

/-- **An attained norm maximum forces constancy in a strictly convex target.**
Let $U$ be a connected open planar domain and $f:U\to F$ harmonic with values in a strictly
convex real normed space. If $\lVert f\rVert$ attains its maximum on $U$ at $p\in U$, then
$f(z)=f(p)$ for every $z\in U$.

Source: proved here. -/
theorem strict_norm_max [StrictConvexSpace ℝ F] (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : HarmonicOnNhd f U) {p : ℂ} (hp : p ∈ U) (hm : IsMaxOn (norm ∘ f) U p) :
    EqOn f (fun _ => f p) U := by
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' ℝ (f p)
  have hb (w : F) : φ w ≤ ‖w‖ := (le_abs_self _).trans ((φ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hφ))
  have hface := supporting_face hU hconn hf φ (fun z hz => (hb _).trans (hm hz)) hp he
  intro z hz; by_contra hne
  have hg : φ (f z) = ‖f p‖ := hface hz
  have hlt := norm_combo_lt_of_ne (hm hz : ‖f z‖ ≤ ‖f p‖) le_rfl hne
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
  have h := hb ((1/2 : ℝ) • f z + (1/2 : ℝ) • f p)
  rw [map_add, map_smul, map_smul, hg, he, smul_eq_mul, smul_eq_mul] at h
  change ‖(1 / 2 : ℝ) • f z + (1 / 2 : ℝ) • f p‖ < ‖f p‖ at hlt
  change 1 / 2 * ‖f p‖ + 1 / 2 * ‖f p‖ ≤ _ at h
  linarith only [h, hlt]

/-- **An affinely spanning harmonic image lies in the interior of its own convex hull.**
Let $f:U\to F$ be harmonic on an open connected planar domain, where $F$ is a finite-dimensional
real normed space. If $f(U)$ affinely spans $F$, then every value of $f$ lies in the interior
of the convex hull of $f(U)$, without taking its closure.

Source: proved here. -/
theorem image_interior [FiniteDimensional ℝ F] (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : HarmonicOnNhd f U) (hs : affineSpan ℝ (f '' U) = ⊤) :
    f '' U ⊆ interior (convexHull ℝ (f '' U)) := by
  let C := convexHull ℝ (f '' U)
  have hc : Convex ℝ C := convex_convexHull ..
  have hi : (interior C).Nonempty := hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((affineSpan_convexHull _).trans hs)
  rintro _ ⟨p, hp, rfl⟩; by_contra hn
  obtain ⟨φ, hφ, hb⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hn hi
  have h := supporting_face hU hconn hf φ (fun z hz => hb _ (subset_convexHull _ _ ⟨z, hz, rfl⟩))
    hp rfl
  have he : φ.toLinearMap.toAffineMap = AffineMap.const ℝ F (φ (f p)) :=
    AffineMap.ext_on hs (by rintro _ ⟨z, hz, rfl⟩; exact h hz)
  apply hφ; ext x
  have hx := AffineMap.congr_fun he x; have h0 := AffineMap.congr_fun he 0
  change φ x = φ (f p) at hx; change φ 0 = φ (f p) at h0
  change φ x = 0
  simpa only [map_zero] using hx.trans h0.symm

end HarmonicImageFaces
