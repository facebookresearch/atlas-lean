/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundlePencilTwist
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilStability
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilEpi

@[expose] public noncomputable section

/-!
# The kernel pencil in the prescribed degree
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts.Presentation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal
open StableBundleModuli

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [SmoothOfRelativeDimension 1 f] {T : PointCharts X}
  [Algebra k X.functionField] {hf : algebraMap k X.functionField = kK f}
  {r n : ℕ} {d : ℤ} (P : T.Presentation f hf r d)

-- A stable bundle that embeds in the kernel, in every lower twist.
private theorem stable_sub {ζ u z : k} (hr : 0 < r) (hn : 0 < n)
    (h : P.Strong n ζ u z) [Epi (P.fibreMapAt P.q n ζ u z)] (l : ℕ) :
    ∃ (E : X.Modules) (hE : IsVectorBundle E (n * r)), IsStable f E (n * r) hE (Nat.mul_pos hn hr) ∧
    bundleDegree f _ _ hE = n * (d + (P.m - (l : ℤ)) * r) ∧
    ∃ j : E ⟶ copies (Fin n ⊕ Fin n) (T.twist P.M (P.q - (l : ℤ))),
      Mono j ∧ j ≫ P.fibreMapAt (P.q - (l : ℤ)) n ζ u z = 0 := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    refine ⟨_, P.fibre_rank P.q n ζ u z, P.stable_fibre_high hr hn h, ?_,
      kernel.ι _, inferInstance, kernel.condition _⟩
    rw [P.fibre_degree, add_sub_cancel_right]
  | succ l ih =>
    obtain ⟨E, hE, hst, hd, j, hj, hker⟩ := ih
    obtain ⟨j', hj', hker'⟩ := P.lower (P.q - (l : ℤ)) n (globalScalarMap f ζ)
      (globalScalarMap f u) (globalScalarMap f z) j hker
    refine ⟨twistDown T.x E, isVectorBundle_twistDown f T.closed hE,
      isStable_twistDown f T.closed hE (Nat.mul_pos hn hr) hst, ?_, ?_⟩
    · rw [bundleDegree_twistDown f T.closed hE, hd]
      push_cast
      ring
    · rw [Nat.cast_succ, ← sub_sub]
      exact ⟨j', hj', hker'⟩

-- Let `r, n > 0` and let `(u, z)` be a parameter at which the section inequality `Strong` holds and
-- the pencil is an epimorphism in the twists `q` and `q - m`. Then its kernel in the twist `q - m`
-- is a stable vector bundle of rank `n r` and degree `n d`.
theorem stable_fibre {ζ u z : k} (hr : 0 < r) (hn : 0 < n)
    (h : P.Strong n ζ u z) [Epi (P.fibreMapAt P.q n ζ u z)]
    [Epi (P.fibreMapAt (P.q - (P.m : ℤ)) n ζ u z)] :
    let hE := P.fibre_rank (P.q - (P.m : ℤ)) n ζ u z
    IsStable f _ (n * r) hE (Nat.mul_pos hn hr) ∧ bundleDegree f _ _ hE = n * d := by
  intro hE
  obtain ⟨F, hF, hs, hd, i, hi, hk⟩ := P.stable_sub hr hn h P.m
  rw [sub_self, zero_mul, add_zero] at hd
  have he : bundleDegree f _ _ hE = n * d := by
    rw [P.fibre_degree]
    ring
  let j := kernel.lift _ i hk
  have hj : Mono j := mono_of_mono_fac (kernel.lift_ι _ i hk)
  have hiso := isIso_of_mono_of_bundleDegree_eq f hF hE j (by rw [hd, he])
  exact ⟨isStable_of_iso f (asIso j).symm hE hF _ hs, he⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts.Presentation
