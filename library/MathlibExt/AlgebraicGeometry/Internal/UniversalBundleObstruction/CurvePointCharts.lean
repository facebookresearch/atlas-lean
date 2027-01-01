/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RationalFunctionModules
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionCharts
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveUniformizerCharts
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PeriodicProducts

@[expose] public noncomputable section

/-!
# Large one-point twists and generation on the two charts
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
open _root_.WantedExt.AlgebraicGeometry.HermitianModels
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

private theorem nonempty_affine_inf {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ⊔ V = ⊤) (hX : ¬ IsAffineOpen (⊤ : X.Opens)) : Nonempty (U ⊓ V : X.Opens) := by
  have hu : Nonempty U := by
    by_contra he
    have hu : U = ⊥ := bot_unique (fun y hy ↦ False.elim (he ⟨⟨y, hy⟩⟩))
    rw [hu, bot_sup_eq] at hUV
    exact hX (hUV ▸ hV)
  have hv : Nonempty V := by
    by_contra he
    have hv : V = ⊥ := bot_unique (fun y hy ↦ False.elim (he ⟨⟨y, hy⟩⟩))
    rw [hv, sup_bot_eq] at hUV
    exact hX (hUV ▸ hU)
  exact ⟨⟨genericPoint _, RationalFunctionModules.genericPoint_mem U,
    RationalFunctionModules.genericPoint_mem V⟩⟩

-- Two affine open sets `U` and `V` that cover an integral scheme and meet, a closed point `x` in
-- `U` but not in `V`, and a function `t` on `U`, nonzero as a rational function, that generates the
-- maximal ideal at `x` and is invertible at every other point of `U`.
structure PointCharts (X : Scheme.{u}) [IsIntegral X] where
  -- The first chart.
  U : X.Opens
  -- The second chart.
  V : X.Opens
  -- The marked point.
  x : X
  -- A uniformizer at the marked point.
  t : Γ(X, U)
  closed : IsClosed ({x} : Set X)
  left : x ∈ U
  right : x ∉ V
  affineU : IsAffineOpen U
  affineV : IsAffineOpen V
  sup : U ⊔ V = ⊤
  overlap : Nonempty (U ⊓ V : X.Opens)
  unit : ∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t
  span : Ideal.span {X.presheaf.germ U x left t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  ne : ratFun left t ≠ 0

include f in
omit [IsAlgClosed k] in
-- A smooth proper integral curve over a field admits charts adapted to some closed point.
theorem exists_pointCharts : Nonempty (PointCharts X) := by
  obtain ⟨x, hx⟩ := exists_isClosed_singleton_of_isProperCurve f
  obtain ⟨U, V, hxU, t, hU, hV, hUV, hxV, hu, hs⟩ := exists_uniformizer_charts f hx
  have hne := nonempty_affine_inf hU hV hUV
    (not_isAffineOpen_top f (IsProperCurve.topologicalKrullDim_eq_one f))
  have ht0 := ratFun_ne_zero hxU hs
    (maximalIdeal_stalk_ne_bot (ne_genericPoint_of_isClosed
      (IsProperCurve.topologicalKrullDim_eq_one f) hx))
  exact ⟨⟨U, V, x, t, hx, hxU, hxV, hU, hV, hUV, hne, hu, hs, ht0⟩⟩

private theorem lineSub_one (E : (rationalPow X 1).Submodule) : lineSub E 1 = E := by
  ext O x
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ho ↦ ?_⟩⟩
  refine ⟨ratTuple O.unop ho x 0, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  simp

omit [SmoothOfRelativeDimension 1 f] in
-- On an integral proper curve over an algebraically closed field there is an `N` such that every
-- subsheaf of the sheaf of rational functions that is a line bundle of degree at least `N` has
-- vanishing first cohomology.
theorem exists_bound_one : ∃ N : ℕ, ∀ (E : (rationalPow X 1).Submodule)
    (he : IsVectorBundle E.toSheafOfModules 1), (N : ℤ) ≤ bundleDegree f _ 1 he →
    Module.finrank k (cohomology f E.toSheafOfModules 1) = 0 := by
  have hdim := IsProperCurve.topologicalKrullDim_eq_one f
  obtain ⟨U, V, t, s, hU, hV, hUV, ht, -, -, hf, -⟩ := exists_affineCharts f hdim
  have hne := nonempty_affine_inf hU hV hUV (not_isAffineOpen_top f hdim)
  obtain ⟨n, hM, hM'⟩ := exists_finrank_cohomology_one_eq_zero f hU hV hUV t ht hne
  let N := (letI := f.sectionsAlgebra U; Module.finrank k (Γ(X, U) ⧸ Ideal.span {t ^ n})) + genus f
  refine ⟨N, fun E he hd ↦ ?_⟩
  have h : lineSheaf E 1 = E.toSheafOfModules := by unfold lineSheaf; rw [lineSub_one]
  have hh := finrank_cohomology_one_lineSheaf_eq_zero f hU hUV t ht hne hf n hM hM' E 1
  rw [h] at hh
  exact hh he (by simpa only [N, Nat.cast_add] using hd)

namespace PointCharts

variable (T : PointCharts X)

-- The chosen parameter in the function field.
abbrev τ : X.functionField := ratFun T.left T.t

-- The chosen parameter is regular on the first chart.
theorem reg : IsRegularOn T.U T.τ := isRegularOn_ratFun T.left T.t

-- The inverse parameter is regular on the overlap.
theorem reg_inv : IsRegularOn (T.U ⊓ T.V) T.τ⁻¹ :=
  isRegularOn_ratFun_inv_inf T.left T.right T.unit

-- The glued bundle twisted by `n` times the marked point, with inverse matrix `T.τ ^ n • M`.
def twist {r : ℕ} (M : Matrix (Fin r) (Fin r) X.functionField) (n : ℤ) :=
  gluedSheaf T.U T.V (T.τ ^ n • M)

private theorem reg_pow (n : ℤ) : IsRegularOn (T.U ⊓ T.V) (T.τ ^ n) := by
  cases n with
  | ofNat m => simpa using isRegularOn_pow_of (T.reg.mono (W' := T.U ⊓ T.V) inf_le_left) m
  | negSucc m => simpa using isRegularOn_pow_of T.reg_inv (m + 1)

variable {r : ℕ} {M N : Matrix (Fin r) (Fin r) X.functionField}

-- The matrix `M` is invertible, and `M` and its inverse are regular on `U ⊓ V`.
structure Transition (M : Matrix (Fin r) (Fin r) X.functionField) : Prop where
  reg : ∀ i j, IsRegularOn (T.U ⊓ T.V) (M i j)
  inv : ∃ N, N * M = 1 ∧ M * N = 1 ∧ ∀ i j, IsRegularOn (T.U ⊓ T.V) (N i j)

variable {T}

-- Twisting preserves two-sided regularity.
theorem Transition.pow (h : T.Transition M) (n : ℤ) : T.Transition (T.τ ^ n • M) := by
  obtain ⟨N, h₁, h₂, hN⟩ := h.inv
  refine ⟨isRegularOn_smul_entries (T.reg_pow n) h.reg, T.τ ^ (-n) • N,
    smul_mul_smul_eq_one ?_ h₁, smul_mul_smul_eq_one ?_ h₂,
    isRegularOn_smul_entries (T.reg_pow (-n)) hN⟩
  · rw [← zpow_add₀ T.ne, neg_add_cancel, zpow_zero]
  · rw [← zpow_add₀ T.ne, add_neg_cancel, zpow_zero]

-- The glued sheaf of a transition is a vector bundle.
theorem Transition.bundle (h : T.Transition M) : IsVectorBundle (gluedSheaf T.U T.V M) r := by
  obtain ⟨N, h₁, h₂, hN⟩ := h.inv
  exact isVectorBundle_gluedSheaf _ _ _ _ h₁ h₂ h.reg T.sup hN

-- Every twist of a transition gives a vector bundle.
theorem Transition.twist_bundle (h : T.Transition M) (n : ℤ) : IsVectorBundle (T.twist M n) r :=
  (h.pow n).bundle

-- Consecutive twists are related by elementary modification at the marked point.
private theorem Transition.twist_iso (h : T.Transition M) (n : ℤ) :
    Nonempty (T.twist M (n - 1) ≅ twistDown T.x (T.twist M n)) := by
  obtain ⟨N, h₁, h₂, hN⟩ := (h.pow n).inv
  have hh := (h.pow n).reg
  have := isIso_twistLift T.left T.unit T.span T.ne h₁ h₂ hN hh T.sup
  have he : T.τ ^ (n - 1) • M = T.τ⁻¹ • (T.τ ^ n • M) := by
    rw [smul_smul, zpow_sub₀ T.ne, zpow_one, div_eq_mul_inv, mul_comm]
  unfold twist
  rw [he]
  exact ⟨asIso (twistLift T.left T.unit T.span T.ne h₁ h₂ hN hh T.sup)⟩

-- The degree of a twist is increased by the rank times the twisting integer.
theorem Transition.twist_degree (h : T.Transition M) (n : ℤ) :
    bundleDegree f _ r (h.twist_bundle n) = bundleDegree f _ r h.bundle + n * r := by
  have step (m : ℤ) : bundleDegree f _ r (h.twist_bundle (m - 1)) =
      bundleDegree f _ r (h.twist_bundle m) - r := by
    obtain ⟨e⟩ := h.twist_iso m
    rw [bundleDegree_eq_of_iso f e _ (isVectorBundle_twistDown f T.closed (h.twist_bundle m)),
      bundleDegree_twistDown f T.closed (h.twist_bundle m)]
  induction n using Int.induction_on with
  | zero => simp [twist]
  | succ n ih =>
    have hm := step (↑n + 1)
    rw [add_sub_cancel_right] at hm
    linarith
  | pred n ih =>
    rw [step, ih]
    ring

end PointCharts

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
